#!/usr/bin/env python3
"""Pre-v0.9.1 Live Audit Closure Gate (agy63e): runs CLAUDE/CODEX repros on /tmp/s1_v25.

Uses mktemp -d, unsets ZED_S1_VERIFY_LIVE_ZERO during emit/check, sets
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 on every executed binary. Exits 0 iff all CLOSED
items pass (--strict-zero-open fails if any STILL_OPEN blocker reproduces).
"""
from __future__ import annotations
import argparse, concurrent.futures, os, random, shutil, subprocess, sys, tempfile, time
from dataclasses import dataclass
from pathlib import Path
REPO = Path(__file__).resolve().parent.parent
RT_C = REPO / "zed/selfhost/stage1_driver/rt_shim.c"
MAIN_C = (
    "extern void s1_init_argv(int,char**); extern long long zed_main(long long);\n"
    "int main(int c,char**v){ s1_init_argv(c,v); return (int)zed_main(0); }\n"
)
SEC = "int with taint(#secret)"
@dataclass
class GateResult:
    gid: str; sec: str; closed_exp: bool; passed: bool; detail: str; dt: float


def _sh(cmd: list[str], cwd: Path = REPO, timeout: int = 60, env: dict | None = None):
    return subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, timeout=timeout)
def _ok(rc: int, o: str, e: str, want: str | None = None) -> tuple[bool, str]:
    return (rc == 0 and (want is None or o == want)), f"rc={rc} {o[:56]} {e[:44]}".strip()
def make_shadow_tree(td: Path) -> tuple[Path, Path]:
    z = td / "zed"; z.mkdir()
    for it in (REPO / "zed").iterdir():
        if it.name == "selfhost":
            sub = z / "selfhost"; sub.mkdir()
            for ch in it.iterdir(): os.symlink(ch, sub / ch.name)
        else: os.symlink(it, z / it.name)
    psh = z / "selfhost" / "probe_63e"; psh.mkdir()
    return z, psh

class Runner:
    def __init__(self, comp: str, cc: str, td: Path, rt_o: Path, mo: Path, pz: Path, psh: Path):
        self.comp, self.cc, self.td, self.rt_o, self.mo = comp, cc, td, rt_o, mo
        self.p_zed, self.p_sh = pz, psh; cd = td / "zed_cache"; cd.mkdir(exist_ok=True)
        self.emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
        self.emit_env.update({"ZED_NO_CACHE": "1", "ZED_CACHE_DIR": str(cd)})
        self.run_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    def compile_run(self, nm: str, src: str, parent: Path | None = None, timeout: int = 90):
        z = (parent or self.td) / f"{nm}.zed"
        z.write_text("PortCaps = [];\n" + src, encoding="utf-8")
        return self.compile_run_file(nm, z, timeout=timeout)
    def compile_run_file(self, nm: str, z: Path, timeout: int = 90) -> tuple[int, str, str]:
        o, b = self.td / f"{nm}.o", self.td / f"{nm}.bin"
        p = _sh([self.comp, "emit-obj", str(z), str(o)], timeout=timeout, env=self.emit_env)
        if p.returncode != 0: return (-900, p.stdout.strip(), p.stderr.strip())
        lk = _sh([self.cc, "-O2", str(o), str(self.rt_o), str(self.mo),
                  "-lm", "-lpthread", "-ldl", "-o", str(b)], timeout=60)
        if lk.returncode != 0: return (-901, lk.stdout.strip(), lk.stderr.strip())
        rp = _sh([str(b)], timeout=30, env=self.run_env)
        return (rp.returncode, rp.stdout.strip(), rp.stderr.strip())
    def expect_reject(self, nm: str, src: str) -> tuple[bool, str]:
        z, o = self.td / f"{nm}.zed", self.td / f"{nm}.o"
        z.write_text("PortCaps = [];\n" + src, encoding="utf-8")
        p = _sh([self.comp, "emit-obj", str(z), str(o)], timeout=60, env=self.emit_env)
        return (p.returncode != 0, ((p.stdout + p.stderr).strip().splitlines() or [""])[0][:88])


def gen_e30_e31_src() -> str:
    rng, ops = random.Random(20261227), ["add", "sub", "mul2", "mul4", "mul8", "shl", "and", "xor", "or", "n"]
    def gen(d: int) -> str:
        if d == 0:
            return rng.choice(["y", "z", "w", str(rng.choice([-13, -3, 1, 2, 3, 5, 7, 9, 255, 5085]))])
        k, a, b = rng.choice(ops), gen(d - 1), gen(d - 1)
        if k in ("add", "sub"): return f"({a} {'+' if k == 'add' else '-'} {b})"
        if k.startswith("mul"): return f"({a} * {k[3:]})"
        if k == "shl": return f"shl({a}, {rng.choice([1, 2, 3])})"
        if k in ("and", "xor", "or"): return f"bit{k.title()}({a}, {b})"
        c, m = rng.choice([255, 5085, 13107]), rng.choice([255, 1023, 4095])
        return f"bitAnd(bitXor(bitAnd({c}, {a}), {c}), {m})"
    env = {"y": 1234 ^ 5, "z": 777 ^ 9, "w": 4321 ^ 3, "bitXor": lambda a, b: a ^ b,
           "bitAnd": lambda a, b: a & b, "bitOr": lambda a, b: a | b, "shl": lambda a, b: a << b}
    fns, chks, h = [], [], "y=bitXor(y0,5); z=bitXor(z0,9); w=bitXor(w0,3);"
    for i in range(80):
        ex = gen(3); val = eval(ex, {"__builtins__": {}}, env)
        if abs(val) <= 10**14:
            fns.append(f"rf_{i}(y0:B,z0:B,w0:B)->int{{{h} {ex}}}")
            chks.append(f"if rf_{i}(1234+k,777+k,4321+k)!={val} {{ return {i + 10}; }};")
    fixed = (
        f"type B = int[-100000..=100000];\ne1(y0:B,z0:B,w0:B)->int{{{h} bitXor(y*2+z*4,y)}}\n"
        f"e2(y0:B,z0:B,w0:B)->int{{{h} (y*2+z*4)*2+y}}\n"
        f"e3(y0:B,z0:B,w0:B)->int{{{h} bitXor(shl(y,1)+shl(z,3),y)}}\n"
        "e4(d:B,v:B)->int=bitAnd(bitXor(bitAnd(5085,bitXor(v,d)),5085),255);\n"
        "e5(d:B,v:B)->int=bitXor(bitAnd(bitXor(bitAnd(5085,bitAnd(v,255)),5085),255),d);\n"
        "chk5(k:int)->bool=e1(1234+k,777+k,4321+k)==4473&&e2(1234+k,777+k,4321+k)==12339"
        "&&e3(1234+k,777+k,4321+k)==9593&&e4(-88482+k,151+k)==20&&e5(-88482+k,151+k)==-88554;\n"
    )
    return (fixed + "\n".join(fns) + "\nmain(m:MainArgs)->int{ k=bitAnd(m.args.len,0);"
            " if !chk5(k){return 1;};\n" + "\n".join(chks)
            + f'\nm.stdout <- "fixed=5,rand={len(chks)}"; 0 }}\n')
UBSAN_C = r"""#include <stdio.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <limits.h>
extern double s1_f64_exp(double), s1_f64_log(double), s1_f64_sin(double), s1_f64_round(double);
extern double s1_f64_pow(double,double), s1_f64_atan2(double,double);
extern int64_t s1_f64_bits_unary(int64_t,int64_t), s1_f64_bits_binary(int64_t,int64_t,int64_t);
extern int64_t s1_pmu_open(int64_t), s1_box_alloc(int64_t,int64_t); extern void s1_rc_drop(int64_t);
extern int64_t s1_arr_from_words_rc(int64_t,int64_t,int64_t), s1_arr_window_late(int64_t,int64_t,int64_t);
extern int64_t s1_arr_sliding_window_step(int64_t,int64_t,int64_t);
static uint64_t d2u(double x){uint64_t u; memcpy(&u,&x,8); return u;}
static double u2d(uint64_t u){double x; memcpy(&x,&u,8); return x;}
int main(void){
  int f=0; double t1=s1_f64_exp(709.5), r1=exp(709.5), t5=s1_f64_atan2(-0.0,-1.0);
  if(!isfinite(t1)||fabs(t1-r1)/r1>=1e-14) f|=1;
  if(fabs(s1_f64_log(0x1p-1074)-log(0x1p-1074))>=1e-12) f|=2;
  if(s1_f64_pow(-1.0,1e20)!=1.0||s1_f64_pow(-1.0,-1e20)!=1.0) f|=4;
  if(fabs(s1_f64_sin(1e20)-sin(1e20))>=1e-12||fabs(s1_f64_sin(1e100)-sin(1e100))>=1e-12) f|=8;
  if(!(t5<0.0&&fabs(t5-atan2(-0.0,-1.0))<1e-14)) f|=16;
  if(s1_f64_round(4503599627370497.0)!=4503599627370497.0) f|=32;
  uint64_t nz=0x8000000000000000ULL, pz=0ULL, qn=0x7FF8000000000000ULL, o=d2u(1.0);
  if((uint64_t)s1_f64_bits_unary(0,(int64_t)nz)!=0ULL) f|=64;
  if((uint64_t)s1_f64_bits_binary(2,(int64_t)nz,(int64_t)pz)!=nz||
     (uint64_t)s1_f64_bits_binary(2,(int64_t)pz,(int64_t)nz)!=nz||
     (uint64_t)s1_f64_bits_binary(3,(int64_t)nz,(int64_t)pz)!=pz||
     (uint64_t)s1_f64_bits_binary(3,(int64_t)pz,(int64_t)nz)!=pz) f|=128;
  if(!isnan(u2d((uint64_t)s1_f64_bits_binary(2,(int64_t)qn,(int64_t)o)))||
     !isnan(u2d((uint64_t)s1_f64_bits_binary(2,(int64_t)o,(int64_t)qn)))) f|=256;
  if(fabs(u2d((uint64_t)s1_f64_bits_unary(10,(int64_t)d2u(1e-20)))-1e-20)>=1e-30||
     fabs(u2d((uint64_t)s1_f64_bits_unary(11,(int64_t)d2u(1e-20)))-1e-20)>=1e-30) f|=512;
  if(s1_pmu_open(999)!=-1) f|=1024;
  int64_t ev=s1_box_alloc(4,0), *ws=(int64_t*)(uintptr_t)ev, eb=s1_box_alloc(1,0);
  ws[0]=INT64_MIN; ws[1]=0; ws[2]=0; ws[3]=1; ((int64_t*)(uintptr_t)eb)[0]=ev;
  int64_t evs=s1_arr_from_words_rc(eb,1,1), w1=s1_arr_window_late(evs,3,0);
  int64_t w2=s1_arr_sliding_window_step(evs,3,2); ws[0]=INT64_MAX;
  int64_t w3=s1_arr_window_late(evs,3,0), w4=s1_arr_sliding_window_step(evs,3,2);
  if(!w1||!w2||!w3||!w4) f|=2048;
  s1_rc_drop(w1); s1_rc_drop(w2); s1_rc_drop(w3); s1_rc_drop(w4); s1_rc_drop(evs);
  printf("ubsan_mask=%d\n",f); return f==0?0:1;
}"""
L148_S1 = "def P : Prop := (1:Int) = 1 \\/-(1:Int) = 1\ntheorem bad : (2:Nat) = 3 := by sorry\n-- -/\n"
INLINE_PROBES = [
    ("CLAUDE_S87", "CLAUDE", True, "s87", "td", "9,9,1,7,8,6,9",
     'N={1->10,2->20}; M={#a<->1,#b<->2}; T={1->"hi",2->"yo"}; L={1->[1,2],2->[3,4]};\n'
     'main(m:MainArgs)->int{ k=5+bitAnd(m.args.len,0); loc={1->10,2->20};\n'
     ' r1=N[k] else #notFound->@sentinel 9; r2=match N[k]{#notFound->9,v->v};\n'
     ' r3=if N[k] is #notFound{1}else{0}; r4=match M.inv[k]{#notFound->7,#a->1,#b->2};\n'
     ' r5=match T[k]{#notFound->8,s->s.len}; r6=match L[k]{#notFound->6,xs->xs.len};\n'
     ' r7=loc[k] else #notFound->@sentinel 9; m.stdout<-"${r1},${r2},${r3},${r4},${r5},${r6},${r7}"; 0}'),
    ("CLAUDE_C54", "CLAUDE", True, "c54", "td", "800000,11,1,1000",
     'struct W{raw:int}\nfv(n:int)->int=(Map((1,W(raw:n)),(2,W(raw:n+8)))[1] else #notFound->W(raw:0)).raw;\n'
     'fk(n:int)->int=Map((W(raw:n),11),(W(raw:n+8),22))[W(raw:n)] else #notFound->0;\n'
     'fz(n:int)->int{a=zset([(n,1)]); (Map((1,a)).get(1) else #notFound->a).zset_count()}\n'
     'fi(n:int)->int=loop i{initial .s=0;while i<500;a=IntervalSet([n..=10,44]);'
     '.s\'=.s+Map((1,a),(2,a)).len;}.s;\nmain(m:MainArgs)->int{k=bitAnd(m.args.len,0);'
     ' m.stdout<-"${fv(800000+k)},${fk(800000+k)},${fz(7+k)},${fi(3+k)}"; 0}'),
    ("CLAUDE_S90", "CLAUDE", True, "s90", "td", "2,2,300,12",
     'f1(k:int)->(int,int)|(Utf8String,int)=if k>3 then (k,1) else ("abc",2);\n'
     'f2(k:int)->[int]|[f64]=if k>3 then [1,2] else [1.5,2.5];\n'
     'f3(k:int)->[int]|[Utf8String]=if k>3 then [1,2] else ["abc","d"];\n'
     'g(v:(int,int)|(Utf8String,int))->int=if v is (Utf8String,int) then 100 else 200;\n'
     'main(m:MainArgs)->int{k=bitAnd(m.args.len,1024);\n'
     ' r1=match f1(k){(a is (int,int))->1,(b is (Utf8String,int))->2};\n'
     ' r2=match f2(k){(a is [int])->1,(b is [f64])->2}; r3=g((9+k,1))+g(("abc",2));\n'
     ' r4=match f3(k){(a is [int])->a.len,(b is [Utf8String])->b.len+10};'
     ' m.stdout<-"${r1},${r2},${r3},${r4}"; 0}'),
    ("CLAUDE_E21_C3", "CLAUDE", True, "e21_c3", "sh", "true,true,true",
     'import verify.proof_audit.trust_closure.{AssumeAxiom,ContractObligationFailure,TrustGraph,\n'
     ' attach_contract_audit,audit_symbol_no_cache,closure_has_trust_only_evidence,make_verified_node};\n'
     'main(m:MainArgs)->int{\n'
     ' ms=audit_symbol_no_cache(TrustGraph(nodes:[],manifest_grants:[]),"a::x") is #err(_);\n'
     ' ax0=[AssumeAxiom(symbol:"a::t",axiom_id:"x",prop:#propTrue)];\n'
     ' nt=make_verified_node("a::t",#propTrue,[],ax0,[],[],[],false);\n'
     ' nc=make_verified_node("a::c",#propTrue,["a::t"],[],[],[],[],false);\n'
     ' ob=[ContractObligationFailure(symbol:"a::b",obligation_id:"e0",prop_text:"x",detail:"r")];\n'
     ' nf=attach_contract_audit(make_verified_node("a::b",#propTrue,[],[],[],[],[],false),ob,[],0);\n'
     ' ax=match audit_symbol_no_cache(TrustGraph(nodes:[nt,nc],manifest_grants:[]),"a::c"){'
     '#ok(cl)->cl.assumes.len==1&&closure_has_trust_only_evidence(cl),#err(_)->false};\n'
     ' rf=match audit_symbol_no_cache(TrustGraph(nodes:[nf],manifest_grants:[]),"a::b"){'
     '#ok(cl)->cl.refuted_obligations.len==1,#err(_)->true};\n'
     ' m.stdout<-"${ms},${ax},${rf}"; if ms&&ax&&rf{0}else{1}}'),
    ("CLAUDE_B26_C127_C147_C148_C152", "CLAUDE", True, "b26_c152", "td", "abcdefghXY)|3|4242|1z1z|4|2",
     'K={a:1,b:4242}; f(q:Utf8String)->Utf8String="abcdefgh"++q++")";\n'
     'g(s:Utf8String,k:int)->Utf8String="${k}${s}";\n'
     'main(m:MainArgs)->int{k=bitAnd(m.args.len,0); s=f(if k==0 then "XY" else "ZW"); xs=[4+k,5]++[6];\n'
     ' st[i in 0..<4]=g("z",i) with st[-1]="ab"++"cd"; a=st[1] else _->"nf"; b=st[1] else _->"nf";\n'
     ' gs=[1+k,2,3,4].group(x->x mod 2).map(gr->gr.orderedValues); g0=gs[0] else _->[];\n'
     ' g1=gs[0] else _->[]; mp={1->2,2->3};'
     ' m.stdout<-"${s}|${xs.len}|${K.b}|${a++b}|${g0.len+g1.len}|${mp::domain.len}"; 0}'),
    ("CODEX_L2_SIN", "CODEX", True, "codex_l2", "zed", None,
     'import lib.ml.llama.num.{sin_f64};\nmain(m:MainArgs)->int{a=sin_f64(1.0e20); b=sin_f64(-1.0e20);\n'
     ' m.stdout<-"${a}"; if a>-0.645251286&&a<-0.645251285&&b>0.645251285&&b<0.645251286{0}else{1}}'),
    ("CODEX_L5_JSON", "CODEX", True, "codex_l5", "zed", "1,1",
     'import lib.codec.json_csv.{json_parse}; import lib.codec.json_stream.{parse_json};\n'
     'main(m:MainArgs)->int{r1=match json_parse("1e400"){#rangeError(_)->1,_->0};\n'
     ' r2=match parse_json("1e400"){#rangeError->1,_->0}; m.stdout<-"${r1},${r2}";'
     ' if r1==1&&r2==1{0}else{1}}'),
    ("CODEX_R4_FIXPOINT", "CODEX", True, "codex_r4", "zed", "true",
     'import bootstrap.fixpoint.{FixpointDigestIndex,fp_digest_index_valid,fp_o1_compare_stage_digests,\n'
     ' fp_new_digest_index};\nmain(m:MainArgs)->int{'
     'bad=FixpointDigestIndex(count:1,w0:[],w1:[],w2:[],w3:[],lens:[]);\n'
     ' ok=!fp_digest_index_valid(bad)&&fp_o1_compare_stage_digests(bad,bad,0)!=1&&'
     '(fp_new_digest_index(1,[],[],[],[],[]) is #invalidDigestIndex); m.stdout<-"${ok}"; if ok{0}else{1}}'),
    ("CODEX_Q4_EGRAPH", "CODEX", True, "codex_q4", "sh", "true",
     'import opt.egraph.cert.policy.{cert_safety_of_tag,cert_safety_of_tag_checked,cj_rule_checked};\n'
     'main(m:MainArgs)->int{ok=(cert_safety_of_tag_checked(-99) is #invalidSafetyTag)&&'
     '(cert_safety_of_tag_checked(3) is #invalidSafetyTag)&&'
     '(cj_rule_checked(1,true,-99) is #invalidSafetyTag)&&'
     '(cert_safety_of_tag(-99) is #crsEliminatesWipe); m.stdout<-"${ok}"; if ok{0}else{1}}'),
    ("CODEX_B5_B6_D2_TGTS", "CODEX", True, "codex_b56", "sh", "true,true,true",
     'import zedc_full.target_types.{parse_full_target,target_descriptor};\n'
     'se(s:Utf8String,w:Utf8String)->bool=match parse_full_target(s){'
     '#ok(t)->target_descriptor(t).slug==w,_->false};\n'
     'main(m:MainArgs)->int{a=se("riscv64-linux","riscv64-linux"); b=se("wasm32-wasip1","wasm32-wasi");\n'
     ' c=se("wasm32-unknown-unknown","wasm32-standalone"); m.stdout<-"${a},${b},${c}";'
     ' if a&&b&&c{0}else{1}}'),
    ("CODEX_B7_RV64_ABI", "CODEX", True, "codex_b7", "zed", None,
     'import backend.riscv64_full.lp64d_abi.{LP64D_LOC,rv64_plan_lp64d_args};\n'
     'main(m:MainArgs)->int{pl=rv64_plan_lp64d_args([true,true,true,true,true,true,true,true,true]);\n'
     ' k8=pl.kinds[8] else _->-1; s8=pl.slots[8] else _->-1; m.stdout<-"k8=${k8},s8=${s8}";\n'
     ' if k8==LP64D_LOC[#f64_in_gpr]&&s8==10&&pl.stk_count==0{0}else{1}}'),
    ("CODEX_M5_INSTALL", "CODEX", True, "codex_m5", "sh", "true",
     'import zedc_full.mcp_install_ops.{read_existing_config};\n'
     'import zedc_full.mcp_install_types.{McpFsBridge};\n'
     'main(m:MainArgs)->int{fs=McpFsBridge(read_utf8:(_p:Utf8String)->#err("EACCES"),'
     'exists:(_p:Utf8String)->true,write_bin:(_p:Utf8String,_bs:[int])->#ok,stateless_stub:false);\n'
     ' ok=read_existing_config(fs,"/x.json") is #cfgReadErr(_); m.stdout<-"${ok}"; if ok{0}else{1}}'),
    ("OPEN_CLAUDE_B209", "STILL_OPEN", False, "open_b209", "td", None,
     'struct Box(A){v:A}\nmain(m:MainArgs)->int{k=bitAnd(m.args.len,0); b:Box([int])=Box(v:[3+k,4]);\n'
     ' v1=b.v[1] else _->-1; if v1==4{0}else{1}}'),
    ("OPEN_CLAUDE_L148_L149_KG", "STILL_OPEN", False, "open_l148_kg", "sh", None,
     'import verify.kernel_gate.lean_lex.{strip_lean_source_auto_checked};\nmain(m:MainArgs)->int{\n'
     ' s="def P:Prop:=(1:Int)=1 \\\\/-(1:Int)=1\\n"++"theorem b:(2:Nat)=3:=by sorry\\n-- -/\\n";\n'
     ' ok=match strip_lean_source_auto_checked(s){(t is Utf8String)->t.contains("sorry"),_->true};\n'
     ' m.stdout<-"kg_catches=${ok}"; if ok{0}else{1}}'),
    ("OPEN_CLAUDE_C149", "STILL_OPEN", False, "open_c149", "td", None,
     'sum(xs:[int])->int=999; f(xs:[int])->int=xs.sum();\nmain(m:MainArgs)->int{'
     ' k=bitAnd(m.args.len,0); r=f([1+k,2,3]); m.stdout<-"sum=${r}"; if r==6{0}else{1}}'),
]

FILE_PROBES = [
    ("HEAD_S597_S598_S601", "HEAD_FIX", "head_s597",
     "zed/tests/w167_14_CRITICAL_S_S597_S598_S601_rtg_tests.zed"),
    ("CODEX_L1_L4_CALM", "CODEX", "codex_calm", "zed/lib/lattices/tests/calm_lattices_tests.zed"),
    ("CODEX_L7_L8_CSR", "CODEX", "codex_csr", "zed/lib/math/tests/sparse_csr_tests.zed"),
    ("CODEX_B11_ARM64_P0", "CODEX", "codex_b11",
     "zed/backend/arm64_full/tests/p1_rea_arm64_direct_regs_fuse_ext_tests.zed"),
    ("CODEX_B12_GPU_ALIGN", "CODEX", "codex_b12",
     "zed/backend/gpu_full/tests/zir_to_gpu_empirical_rtg_tests.zed"),
    ("CODEX_Q5_GPU_QUANT", "CODEX", "codex_q5", "zed/backend/gpu_full/tests/quant_tests.zed"),
]
def run_all_checks(r: Runner, jobs: int) -> list[GateResult]:
    tasks: list[tuple[str, str, bool, object]] = []
    add = lambda gid, sec, exp, fn: tasks.append((gid, sec, exp, fn))
    pmap = {"td": r.td, "zed": r.p_zed, "sh": r.p_sh}
    add("CLAUDE_E30_E31", "CLAUDE", True, lambda: _ok(*r.compile_run("e30", gen_e30_e31_src())))
    for gid, sec, exp, tag, pk, want, src in INLINE_PROBES:
        add(gid, sec, exp, lambda t=tag, s=src, p=pmap[pk], w=want: _ok(*r.compile_run(t, s, p), w))
    for gid, sec, tag, rel in FILE_PROBES:
        add(gid, sec, True, lambda t=tag, fp=REPO / rel: _ok(*r.compile_run_file(t, fp)))
    def rej_grp(cases: list[tuple[str, str]], pos: tuple[str, str] | None = None):
        rj = [r.expect_reject(n, s)[0] for n, s in cases]
        if pos is None: return all(rj), f"refused={sum(rj)}/{len(rj)}"
        rc, _, _ = r.compile_run(*pos)
        return all(rj) and rc == 0, f"refused={sum(rj)}/{len(rj)} pos_rc={rc}"
    s86m = "main(m:MainArgs)->int{k=bitAnd(m.args.len,1024); xs=[1,2]; "
    add("CLAUDE_S86", "CLAUDE", True, lambda: rej_grp([
        ("s86_t", f"u(p:(int,int))->int{{(a,b)=p;b}}\n{s86m}u((1,xs[k+2]))}}"),
        ("s86_a", f"u(p:[int])->int=p.sum();\n{s86m}u([xs[k],xs[k+2]])}}"),
        ("s86_m", f"u(p:Map(int,int))->int=p.len;\n{s86m}u(Map((1,xs[k+2])))}}"),
        ("s86_s", f"struct R{{p:(int,int)}}\n{s86m}R(p:(1,xs[k+2])).p[1]}}"),
    ]))
    pkd, atd = "pick(x:int,y:int[0..=3])->int=[10,20,30,40][y]+x;\n", (
        "struct P{a:int}\nP.at(k:int[0..=3])->int=[1,2,3,4][k]+this.a;\n")
    add("CLAUDE_S76", "CLAUDE", True, lambda: rej_grp([
        ("s76_u", f"{pkd}main(m:MainArgs)->int{{n=m.args.len; n.pick(n+8)}}"),
        ("s76_m", f"{atd}main(m:MainArgs)->int{{n=m.args.len; P(a:1).at(n+8)}}"),
        ("s76_i", f"{pkd}main(m:MainArgs)->int{{n=m.args.len; n ~pick~ (n+8)}}"),
        ("s76_n", f"{atd}main()->int=P(a:1).at(-5);"),
    ], ("s76_ok", f"{atd}main()->int=if P(a:1).at(2)==4{{0}}else{{1}};")))
    def chk_c61():
        wt = shutil.which("wasmtime")
        if not wt: return False, "wasmtime missing"
        z, w = r.td / "c61.zed", r.td / "c61.wasm"
        z.write_text(
            "PortCaps=[];\nfact(n:int)->int=loop i{initial .p=1;while i<n;.p'=.p*(i+1);}.p;\n"
            "main(m:MainArgs)->int{k=bitAnd(m.args.len,0); big=9223372036854775807+k; nan=0.0/0.0;\n"
            " lp=loop i{initial .s=0;while i<200000;xs=[i,k,3,4];.s'=.s+xs.len;}.s;\n"
            ' m.stdout<-"${fact(25+k)}|${big+1}|${[[1,k],[2,3]]==[[1,k],[2,3]]}"'
            '++"|${[nan]==[nan]}|${[0.0]==[-0.0]}|${0.1+0.2}|${lp}"; 0}\n', encoding="utf-8")
        if _sh([r.comp, "emit-wasm", str(z), str(w)], env=r.emit_env).returncode != 0:
            return False, "emit-wasm failed"
        wr = _sh([wt, str(w)], timeout=30); out = wr.stdout.strip()
        exp = "15511210043330985984000000|9223372036854775808|true|false|true|0.30000000000000004|800000"
        return (wr.returncode == 0 and out == exp), f"rc={wr.returncode} {out[:44]}"
    add("CLAUDE_C61", "CLAUDE", True, chk_c61)
    def chk_s80():
        sm = f"main()->int{{s:{SEC}=5;f(s,1)}}"
        ok_r, msg_r = rej_grp([
            ("s80_1", f"pub(x:int)->int=x;\nf(s:{SEC},n:int)->int=pub(match(s,n){{(5,_)->1,_->2}});\n{sm}"),
            ("s80_2", f"struct B{{k:int,v:int}}\npub(x:int)->int=x;\n"
             f"f(s:{SEC},n:int)->int=pub(if B(k:s,v:n)==B(k:5,v:1) then 1 else 2);\n{sm}"),
            ("s80_3", f"pub(x:int)->int=x;\ng(p:({SEC},int))->int=pub(p[1]);\n"
             f"f(s:{SEC},n:int)->int=g((n,s));\n{sm}"),
            ("s80_4", f"pub(x:int)->int=x;\ntwo(s:{SEC},n:int)->({SEC},int)=(n,s);\n"
             f"f(s:{SEC},n:int)->int=pub(two(s,n)[1]);\n{sm}"),
            ("s80_5", f"struct R{{k:{SEC},v:int}}\n@cryptosafe f(a:R)->bool=a==R(k:5,v:1);\nmain()->int=0;"),
        ], ("s80_pos", f"pub(x:int)->int=x;\ng(p:({SEC},int))->int=pub(p[1]);\n"
            f"f(s:{SEC},n:int)->int=g((s,n));\nmain()->int{{s:{SEC}=5;if f(s,42)==42{{0}}else{{1}}}}"))
        cz, co = r.td / "s80_ct.zed", r.td / "s80_ct.o"
        cz.write_text(f"PortCaps=[];\nstruct R{{k:{SEC},v:int}}\n"
                      f"@cryptosafe eq_r(a:R,b:R)->bool with taint(#secret)=a==b;\nmain()->int=0;\n")
        cp = _sh([r.comp, "emit-obj", str(cz), str(co)], env=r.emit_env)
        ct = cp.returncode != 0 or ("s1_val_eq" not in _sh(["objdump", "-d", "-r", str(co)]).stdout)
        return ok_r and ct, f"{msg_r} ct={ct}"
    add("CLAUDE_S80", "CLAUDE", True, chk_s80)
    def chk_b256_b258():
        z, o, c, b = r.td / "b256.zed", r.td / "b256.o", r.td / "b256.c", r.td / "b256.bin"
        z.write_text(
            "PortCaps=[];\nwork(x:int,k:int)->int=loop i{initial .a=x;while i<30;"
            ".a'=if .a>1000000{.a mod 1000+k}else{.a*3+bitXor(.a,i)};}.a;\n"
            '@export_c("pk") pk(op:int,x:int)->int{r=if op==0{work(x,1)}else{work(x,2)};'
            " if op==0{100}else if r==-5{r}else{200}}\n"
            '@export_c("gt_e") gt_e(a:int,b:int)->int=if a>b{1}else{0};\n'
            "local sc(xs:[int],k:int,d:int)->int=if d<=0{0}else{v=xs[0] else _->0;"
            "(if v>1000{k}else{1})+sc(xs,k,d-1)};\n"
            '@export_c("cnt_e") cnt_e(xs:[int],k:int)->int=sc(xs,k,3);\n'
            "main(m:MainArgs)->int=pk(1,5)+sc([1,2,bitAnd(m.args.len,63)],10,2);\n")
        if _sh([r.comp, "emit-obj", str(z), str(o)], env=r.emit_env).returncode != 0: return False, "fail"
        c.write_text(
            "#include <stdio.h>\n#include <stdint.h>\nextern void s1_init_argv(int,char**), "
            "s1_int_drop(int64_t);\nextern int64_t s1_int_shl(int64_t,int64_t), "
            "s1_int_neg_slow(int64_t), s1_box_alloc(int64_t,int64_t), "
            "s1_arr_from_words_rc(int64_t,int64_t,int64_t);\n"
            'extern int64_t pk(int64_t,int64_t) __asm__("zed$entry$pk"), '
            'gt(int64_t,int64_t) __asm__("zed$entry$gt_e"), '
            'cnt(int64_t,int64_t) __asm__("zed$entry$cnt_e");\n'
            "int main(int c,char**v){s1_init_argv(c,v); int64_t r1=pk(0,5), pb=s1_int_shl(1,70), "
            "nb=s1_int_neg_slow(pb); s1_int_drop(pb); int64_t r2=gt(5,nb); s1_int_drop(nb); "
            "int64_t buf=s1_box_alloc(1,0); ((int64_t*)(uintptr_t)buf)[0]=5000; "
            'int64_t r3=cnt(s1_arr_from_words_rc(buf,1,0),10); printf("%lld,%lld,%lld",'
            "(long long)r1,(long long)r2,(long long)r3); return (r1==100&&r2==1&&r3==30)?0:1;}\n")
        subprocess.run([r.cc, "-O2", str(c), str(o), str(r.rt_o), "-lm", "-lpthread", "-ldl",
                        "-o", str(b)], check=True)
        rp = _sh([str(b)], timeout=15, env=r.run_env)
        return _ok(rp.returncode, rp.stdout.strip(), rp.stderr.strip(), "100,1,30")
    add("CLAUDE_B256_B257_B258", "CLAUDE", True, chk_b256_b258)

    def chk_head_b233_e29_e32():
        bf = REPO / "zed/tests/w167_05_CRITICAL_B_B233_rtg_tests.zed"
        p = _sh([r.comp, "check", str(bf)], env=r.emit_env)
        pmu = (REPO / "zed/selfhost/stage1_driver/ir_opt_pmu_helpers.zed").read_text()
        b_ok = p.returncode == 0 and "same_v_or_c(ic, cv, res_a(al, gi(a2, r1, -1)), r2)" in pmu
        e29 = "run_stage1_build_and_link_with_ops" in (
            REPO / "zed/selfhost/zedc_full/stage1_build_link.zed").read_text()
        e32 = "dispatch_os_stage1_run_with_ops" in (REPO / "zed/selfhost/zedc_full/main.zed").read_text()
        return b_ok and e29 and e32, f"b233_chk={p.returncode} e29={e29} e32={e32}"
    add("HEAD_B233_E29_E32", "HEAD_FIX", True, chk_head_b233_e29_e32)
    w63 = ('import{promoteWatchProbeToTest}from"./zed/tooling/vscode_ext/src/dagMargin.js";'
           'const s="sq(x:int)->int=x*x test{\\n 1->1,\\n 2->4\\n}\\n//> sq(7)\\n";'
           'const r=promoteWatchProbeToTest(s,4,"49");'
           'console.log(Boolean(r.ok&&r.updatedSource&&r.updatedSource.includes("2->4,")))')
    d3_js = str(REPO / "docs/site/runtime/test_audit_regressions.mjs")
    cmd_checks = [
        ("CLAUDE_D24_M1", "CLAUDE", ["node", str(REPO / "scripts/tests/test_mcp_lsp_live_stdio_m1.mjs"),
         "--self-test"], lambda p: p.returncode == 0 and "verify_pending_disk_unchanged"
         in (REPO / "zed/selfhost/zedc_full/cli_stdio_rpc.zed").read_text()),
        ("CLAUDE_T11_L2_L3", "CI_DOCS", ["node", str(REPO / "scripts/tests/test_lean_audit_l2_l3.mjs")],
         lambda p: p.returncode == 0),
        ("CLAUDE_W50_W66_DOCS", "CI_DOCS",
         ["python3", str(REPO / "scripts/verify_evergreen_docs_and_examples.py"), "--zedc", r.comp],
         lambda p: p.returncode == 0),
        ("CLAUDE_W63_VSCODE", "CI_DOCS", ["node", "--input-type=module", "-e", w63],
         lambda p: p.returncode == 0 and "true" in p.stdout),
        ("CODEX_D3_SITE_AUDIT", "CI_DOCS", ["node", d3_js],
         lambda p: p.returncode == 0 and "AUDIT_JS_REGRESSIONS_OK" in p.stdout),
    ]
    for gid, sec, cmd, pred in cmd_checks:
        add(gid, sec, True, lambda c=cmd, pr=pred: (lambda p: (pr(p), f"rc={p.returncode}"))(_sh(c)))
    add("CODEX_E1_E2_VSCODE", "CI_DOCS", True, lambda: (lambda rcs: (all(c == 0 for c in rcs), f"rcs={rcs}"))(
        [_sh(["node", t], cwd=REPO / "zed/tooling/vscode_ext", timeout=30).returncode for t in [
            "test/audit_codex_e1_e2_lsp_mcp_client.test.js", "test/lifecycle_mcp_e1_e2.test.js",
            "test/lspClient_audit_e1_e2.test.mjs", "test/test_lsp_mcp_client_e1_e2.mjs"]]))
    def chk_l148_js_xt():
        f1, f2 = r.td / "l148_1.lean", r.td / "l148_2.lean"
        f1.write_text(L148_S1); f2.write_text("theorem b5 : (2:Nat) = 3 := by\n  stop\n  rfl\n")
        p1 = _sh(["node", str(REPO / "scripts/lean_audit_common.mjs"), "token-audit", str(f1)])
        p2 = _sh(["node", str(REPO / "scripts/lean_audit_common.mjs"), "token-audit", str(f2)])
        xt_s = (
            "import tooling.zed_xtask.lean_gate_lex.{strip_lean_comments_and_strings_auto};\n"
            "chk(s:Utf8String)->bool=match strip_lean_comments_and_strings_auto(s){"
            '#ok(t)->t.contains("sorry"),#err(_)->true};\nmain(m:MainArgs)->int{\n'
            ' o1=chk("def P:Prop:=(1:Int)=1 \\\\/-(1:Int)=1\\n"++"theorem b:(2:Nat)=3:=by sorry\\n");\n'
            ' s2="def αr:=1\\n@[deprecated αr\\"\\\\\\"\\"] def w:=1\\n";\n'
            ' o2=chk(s2++"theorem b:(2:Nat)=3:=by sorry\\n"); m.stdout<-"${o1},${o2}"; if o1&&o2{0}else{1}}')
        rc, o, _ = r.compile_run("l148_xt", xt_s, parent=r.p_zed)
        ok = p1.returncode != 0 and p2.returncode != 0 and rc == 0
        return ok, f"js=({p1.returncode},{p2.returncode}) xt={rc}:{o}"
    add("CLAUDE_L148_L149_JS_XT", "CI_DOCS", True, chk_l148_js_xt)
    def chk_ubsan():
        clang = shutil.which("clang")
        if not clang: return False, "clang missing"
        hc, exe = r.td / "codex_ubsan.c", r.td / "codex_ubsan.bin"
        hc.write_text(UBSAN_C, encoding="utf-8")
        if _sh([clang, "-O1", "-fno-strict-aliasing", "-fsanitize=undefined,float-cast-overflow",
                "-fno-sanitize-recover=all", str(hc), str(RT_C), "-lm", "-lpthread", "-ldl",
                "-o", str(exe)]).returncode != 0: return False, "clang compile fail"
        rp = _sh([str(exe)], timeout=30, env=r.run_env)
        return rp.returncode == 0 and "ubsan_mask=0" in rp.stdout, f"rc={rp.returncode} {rp.stdout.strip()}"
    add("CODEX_T1_T7_T10_T12", "CODEX", True, chk_ubsan)
    def chk_pk2_r6():
        sd = r.td / "curl_stub"; sd.mkdir(exist_ok=True)
        (sd / "curl").write_text("#!/bin/sh\nexit 22\n"); (sd / "curl").chmod(0o755)
        env = dict(os.environ, PATH=f"{sd}:{os.environ['PATH']}",
                   ASDF_INSTALL_PATH=str(r.td / "asdf_inst"), ASDF_INSTALL_VERSION="0.9.1")
        p1 = _sh(["bash", str(REPO / "packaging/mise-asdf/bin/install")], timeout=15, env=env)
        p2 = _sh(["bash", str(REPO / "packaging/mise-asdf/bin/list-all")], timeout=15, env=env)
        return p1.returncode != 0 and p2.returncode != 0, f"inst={p1.returncode} list={p2.returncode}"
    add("CODEX_PK2_R6", "CODEX", True, chk_pk2_r6)
    def chk_q6_s2_r5_s4_w1():
        c1 = _sh(["clang", "-fsyntax-only", "-Wall", "-Wextra", "-Wsometimes-uninitialized", "-Werror",
                  str(REPO / "benchmarks/c_vs_zed/ecdsa_p256_verify/ecdsa_p256_verify.c")]).returncode
        c2 = _sh(["clang", "-fsyntax-only", "-Wall", "-Wextra", "-Werror",
                  str(REPO / "benchmarks/c_vs_zed/nn_train/viterbi_hmm.c")]).returncode
        r5 = _sh(["bash", str(REPO / "scripts/build_pure_zed_release.sh"), "check-version-sync"]).returncode
        s4 = all((REPO / f"packaging/{f}").read_bytes() == (REPO / f"docs/site/{f}").read_bytes()
                 for f in ("install.sh", "install.ps1"))
        w1 = "<<<<<<<" not in (REPO / "zed/selfhost/stage1_driver/mod_topo.zed").read_text()
        return (c1 == 0 and c2 == 0 and r5 == 0 and s4 and w1), f"q6={c1} s2={c2} r5={r5} s4={s4} w1={w1}"
    add("CODEX_Q6_S2_R5_S4_W1", "CODEX", True, chk_q6_s2_r5_s4_w1)
    s559 = "main(m:MainArgs)->int{xs=[(1,2)]; (p,q)=xs[m.args.len+5]; p+q}"
    add("OPEN_CLAUDE_S559", "STILL_OPEN", False,
        lambda: (lambda rj, msg: (rj, f"refused={rj} {msg[:64]}"))(*r.expect_reject("open_s559", s559)))
    add("OPEN_CLAUDE_T427_TEST", "STILL_OPEN", False, lambda: (lambda p: (
        p.returncode == 0, f"rc={p.returncode} {(p.stderr.strip().splitlines() or [''])[-1][:60]}"))(
        _sh(["python3", str(REPO / "scripts/test_verify_v091_c_vs_zed_multicore.py")], timeout=30)))
    add("OPEN_CI_Q1_ORPHAN_EC", "STILL_OPEN", False, lambda: (lambda p1, p2: (
        p1.returncode == 0 and p2.returncode == 0, f"list={p1.returncode} ec={p2.returncode}"))(
        _sh(["bash", str(REPO / "scripts/check_all_test_suites.sh"), "--list-counts"], timeout=30),
        _sh(["bash", str(REPO / "scripts/check_all_test_suites.sh"), "--check-exit-codes"], timeout=30)))
    def chk_stale_s1v25():
        _, o1, _ = r.compile_run("stale_b233", (
            "@declassify nargs(m:MainArgs)->int=m.args.len;\n"
            "k1(i:int[0..=1],p:int,q:int)->int{cs=[0,1];ys=[q,p];c=cs[i];y=ys[i];"
            "rs=[p,y];if c<2&&c>=0 then rs[c] else -1}\n"
            "main(m:MainArgs)->int{i:int[0..=1]=if nargs(m)>5 then 1 else 0;"
            ' r=k1(i,10,20); m.stdout<-"${r}"; if r==10{0}else{1}}'))
        _, o2, _ = r.compile_run("stale_s597", (
            "main(m:MainArgs)->int{k=bitAnd(m.args.len,0);a:Map(int,int)={1->10+k,3->40+k};"
            ' m.stdout<-"${a.where((v:int)->v>20).len}"; 0}'))
        _, o3, _ = r.compile_run("stale_s632", (
            'main(m:MainArgs)->int{k=bitAnd(m.args.len,0); m.stdout<-"${clamp(lo:1,hi:9,x:5+k)}"; 0}'))
        rj4, _ = r.expect_reject("stale_s654", (
            f"struct Rec{{x:int,y:int}}\nRec.m1()->int=this.x;\n"
            f"f(s:{SEC})->int=Rec(x:s,y:1).m1();\nmain()->int{{s:{SEC}=6;f(s)}}"))
        ok = o1 == "10" and o2 == "1" and o3 == "5" and rj4
        return ok, f"B233={o1}(10) S597={o2}(1) S632={o3}(5) S654={rj4}"
    add("OPEN_STALE_S1V25_BIN", "STILL_OPEN", False, chk_stale_s1v25)
    def exec_one(item: tuple[str, str, bool, object]) -> GateResult:
        gid, sec, exp, fn = item; t0 = time.monotonic()
        try: ok, detail = fn()
        except Exception as exc: ok, detail = False, f"EXC: {exc}"
        return GateResult(gid, sec, exp, bool(ok), detail, round(time.monotonic() - t0, 2))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(exec_one, tasks))


def main() -> int:
    ap = argparse.ArgumentParser(description="Pre-v0.9.1 Live Audit Closure Gate (agy63e)")
    ap.add_argument("--compiler", default=os.environ.get("ZED_COMPILER") or "/tmp/s1_v25")
    ap.add_argument("--jobs", type=int, default=min(6, os.cpu_count() or 4))
    ap.add_argument("--strict-zero-open", action="store_true")
    args = ap.parse_args(); cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not os.access(args.compiler, os.X_OK) or not cc:
        print(f"ERROR: compiler/cc missing ({args.compiler}, {cc})", file=sys.stderr); return 2
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="agy63e_gate_") as td_s:
        td = Path(td_s); pz, psh = make_shadow_tree(td)
        rt_o, mc, mo = td / "rt_shim.o", td / "main_shim.c", td / "main_shim.o"
        mc.write_text(MAIN_C, encoding="utf-8")
        subprocess.run([cc, "-O2", "-ffp-contract=off", "-c", str(RT_C), "-o", str(rt_o)], check=True)
        subprocess.run([cc, "-O2", "-c", str(mc), "-o", str(mo)], check=True)
        res = run_all_checks(Runner(args.compiler, cc, td, rt_o, mo, pz, psh), args.jobs)
    c_ok = [x for x in res if x.closed_exp and x.passed]
    c_reg = [x for x in res if x.closed_exp and not x.passed]
    s_op = [x for x in res if not x.closed_exp and not x.passed]
    n_cl = [x for x in res if not x.closed_exp and x.passed]
    print(f"=== AGY63E LIVE AUDIT CLOSURE GATE ({args.compiler}, {time.monotonic()-t0:.1f}s) ===")
    for x in res:
        tag = "CLOSED_OK" if (x.closed_exp and x.passed) else (
            "REGRESSION" if x.closed_exp else ("NOW_CLOSED" if x.passed else "STILL_OPEN"))
        print(f"  [{tag:10s}] {x.gid:30s} ({x.dt:5.2f}s)  {x.detail}")
    print(f"\nSUMMARY: closed_verified={len(c_ok)}/{len(c_ok)+len(c_reg)}"
          f" regressions={len(c_reg)} still_open={len(s_op)} newly_closed={len(n_cl)}")
    if s_op:
        print("\n!!! STILL OPEN PRE-v0.9.1 BLOCKERS (LIVE REPRODUCED) !!!")
        for x in s_op: print(f"  - {x.gid}: {x.detail}")
    if c_reg:
        print("\n!!! REGRESSIONS IN CLOSED ITEMS !!!")
        for x in c_reg: print(f"  - {x.gid}: {x.detail}")
        return 1
    return 1 if (args.strict_zero_open and s_op) else 0
if __name__ == "__main__": raise SystemExit(main())
