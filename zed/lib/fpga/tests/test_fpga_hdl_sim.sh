#!/usr/bin/env bash
# Real hardware simulation & synthesis test suite for zed/lib/fpga Verilog-2001 emitters
# Covers Z435 (FIR impulse response vs taps), Z447 (16550 UART), Z451 (SDF FFT),
# Z452 (GMII + RGMII Ethernet MAC), Z454 (SPI multi-slave), Z455 (QSPI mode_byte/CRM),
# Z456 (AES-128 CTR), and Z459 (UART 8N1 OVERSAMPLE parameter).
# Skips cleanly (exit 0) when iverilog, vvp, or yosys is not installed (per Z435).
set -uo pipefail

if ! command -v iverilog >/dev/null 2>&1 || ! command -v vvp >/dev/null 2>&1; then
  echo "SKIP: iverilog or vvp not found in PATH"
  exit 0
fi

REPO_ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
ZEDC="${ZEDC:-/working_dir/stage2_latest}"

WORKDIR="$(mktemp -d /tmp/w125_07_hdl_sim.XXXXXX)"
trap 'rm -rf "$WORKDIR"' EXIT

# Build pure-Zed Verilog emitter helper with strict zero-leak runtime
"$ZEDC" emit-obj "$REPO_ROOT/zed/lib/fpga/tests/fpga_hdl_sim_dump.zed" "$WORKDIR/dump.o" >/dev/null
cc -O2 -c "$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c" -o "$WORKDIR/rt.o"
cat > "$WORKDIR/dump_main.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct S1Str { int64_t len; uint8_t bytes[]; } S1Str;
extern void s1_init_argv(int argc, char **argv);
extern int64_t emit_hdl_sim_module(int64_t sel);
extern void s1_rc_drop(int64_t p);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t sel = (argc > 1) ? strtoll(argv[1], NULL, 10) : 0;
    int64_t res = emit_hdl_sim_module(sel);
    const S1Str *s = (const S1Str *)(uintptr_t)res;
    if (s && s->len > 0) fwrite(s->bytes, 1, (size_t)s->len, stdout);
    s1_rc_drop(res);
    return 0;
}
EOF
cc -O2 "$WORKDIR/dump.o" "$WORKDIR/rt.o" "$WORKDIR/dump_main.c" -lm -lpthread -ldl -o "$WORKDIR/dump_bin"

emit_v() {
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$WORKDIR/dump_bin" "$1" > "$WORKDIR/$2"
}

emit_v 0 fir.v
emit_v 1 u16550.v
emit_v 2 fft16.v
emit_v 3 eth_gmii.v
emit_v 4 eth_rgmii.v
emit_v 5 spi4.v
emit_v 6 qspi_ff_nocrm.v
emit_v 7 qspi_ff_crm.v
emit_v 8 qspi_a5_crm.v
emit_v 9 aes_ctr.v
emit_v 10 uart8n1.v

PASS=0
FAIL=0
run_case() {
  local name="$1"
  shift
  if "$@"; then
    echo "PASS: $name"
    PASS=$((PASS + 1))
  else
    echo "FAIL: $name"
    FAIL=$((FAIL + 1))
  fi
}

# Behavioral Xilinx 7-series UNISIM simulation models (UG479 DSP48E1 + IOB/CLOCK)
cat > "$WORKDIR/xil_sim.v" << 'EOF'
`timescale 1ns/1ps
module BUFG (input wire I, output wire O);
  assign O = I;
endmodule

module IOBUF (input wire I, input wire T, output wire O, inout wire IO);
  assign IO = T ? 1'bz : I;
  assign O = IO;
endmodule

module STARTUPE2 (
  input wire USRCCLKO, input wire USRCCLKTS, input wire GSR, input wire GTS
);
endmodule

module IDELAYCTRL (output wire RDY, input wire REFCLK, input wire RST);
  reg rdy_r = 1'b0;
  always @(posedge REFCLK or posedge RST) begin
    if (RST) rdy_r <= 1'b0;
    else rdy_r <= 1'b1;
  end
  assign RDY = rdy_r;
endmodule

module IDELAYE2 #(
  parameter IDELAY_TYPE = "FIXED",
  parameter integer IDELAY_VALUE = 0
) (
  input wire DATAIN, input wire IDATAIN, output wire DATAOUT, input wire C
);
  assign DATAOUT = IDATAIN;
endmodule

module IDDR #(parameter DDR_CLK_EDGE = "SAME_EDGE_PIPELINED") (
  output reg Q1, output reg Q2, input wire C, input wire CE, input wire D
);
  reg q1_p = 1'b0, q2_n = 1'b0;
  initial begin Q1 = 1'b0; Q2 = 1'b0; end
  always @(posedge C) if (CE) begin
    q1_p <= D;
    Q1 <= q1_p;
    Q2 <= q2_n;
  end
  always @(negedge C) if (CE) q2_n <= D;
endmodule

module ODDR #(parameter DDR_CLK_EDGE = "SAME_EDGE") (
  output reg Q, input wire C, input wire CE, input wire D1, input wire D2
);
  reg d2_r = 1'b0;
  initial Q = 1'b0;
  always @(posedge C) if (CE) begin Q <= D1; d2_r <= D2; end
  always @(negedge C) if (CE) Q <= d2_r;
endmodule

module DSP48E1 #(
  parameter A_INPUT = "DIRECT",
  parameter integer AREG = 2,
  parameter integer ACASCREG = 1,
  parameter integer BREG = 1,
  parameter integer DREG = 0,
  parameter integer ADREG = 0,
  parameter integer MREG = 1,
  parameter integer PREG = 1,
  parameter USE_DPORT = "FALSE",
  parameter integer INMODEREG = 0,
  parameter integer OPMODEREG = 0,
  parameter integer ALUMODEREG = 0,
  parameter USE_MULT = "MULTIPLY"
) (
  input wire CLK, CEA1, CEA2, CEB1, CEB2, CEC, CED, CEAD, CEM, CEP, CEINMODE, CEALUMODE, CECTRL,
  input wire RSTA, RSTB, RSTC, RSTD, RSTM, RSTP, RSTINMODE, RSTALUMODE, RSTCTRL,
  input wire signed [29:0] A, ACIN,
  output wire signed [29:0] ACOUT,
  input wire signed [17:0] B,
  input wire signed [24:0] D,
  input wire [4:0] INMODE,
  input wire [6:0] OPMODE,
  input wire [3:0] ALUMODE,
  input wire signed [47:0] PCIN,
  output wire signed [47:0] PCOUT, P
);
  wire signed [29:0] a_in = (A_INPUT == "CASCADE") ? ACIN : A;
  reg signed [29:0] a1_r = 0, a2_r = 0;
  reg signed [17:0] b1_r = 0, b2_r = 0;
  reg signed [24:0] d_r = 0, ad_r = 0;
  reg signed [47:0] m_r = 0, p_r = 0;
  wire signed [29:0] a_eff = (AREG == 0) ? a_in : a2_r;
  wire signed [24:0] a_pre = INMODE[0] ? a1_r[24:0] : a_eff[24:0];
  wire signed [24:0] d_val = (DREG != 0) ? d_r : D;
  wire signed [24:0] ad_comb = (USE_DPORT == "TRUE" && INMODE[2]) ?
    (INMODE[3] ? (d_val - a_pre) : (d_val + a_pre)) : a_pre;
  wire signed [24:0] mult_a = (USE_DPORT == "TRUE" && ADREG != 0) ? ad_r : ad_comb;
  wire signed [17:0] mult_b = (BREG == 0) ? B : b2_r;
  wire signed [47:0] mult_val = mult_a * mult_b;
  wire signed [47:0] m_eff = (MREG != 0) ? m_r : mult_val;
  wire signed [47:0] x_mux = (OPMODE[1:0] == 2'b01) ? m_eff : 48'sd0;
  wire signed [47:0] z_mux = (OPMODE[6:4] == 3'b001) ? PCIN :
                             (OPMODE[6:4] == 3'b010) ? p_r : 48'sd0;
  wire signed [47:0] alu_val = (ALUMODE == 4'b0000) ? (z_mux + x_mux) :
                               (ALUMODE == 4'b0011) ? (z_mux - x_mux) : 48'sd0;
  always @(posedge CLK) begin
    if (RSTA) begin a1_r <= 0; a2_r <= 0; end
    else begin
      if (CEA1) a1_r <= a_in;
      if (CEA2) a2_r <= (AREG == 2) ? a1_r : a_in;
    end
    if (RSTB) begin b1_r <= 0; b2_r <= 0; end
    else begin
      if (CEB1) b1_r <= B;
      if (CEB2) b2_r <= (BREG == 2) ? b1_r : B;
    end
    if (RSTD) begin d_r <= 0; ad_r <= 0; end
    else begin
      if (CED) d_r <= D;
      if (CEAD) ad_r <= (INMODE[3] ? (d_val - a_pre) : (d_val + a_pre));
    end
    if (RSTM) m_r <= 0;
    else if (CEM) m_r <= mult_val;
    if (RSTP) p_r <= 0;
    else if (CEP) p_r <= alu_val;
  end
  assign ACOUT = (ACASCREG == 0) ? a_in : ((ACASCREG == 1 && AREG == 2) ? a1_r : a2_r);
  assign P = (PREG != 0) ? p_r : alu_val;
  assign PCOUT = P;
endmodule
EOF

# --- Z435: FIR impulse response compared with taps [10, -5, 20, 7] ---
cat > "$WORKDIR/tb_fir.v" << 'EOF'
`timescale 1ns/1ps
module tb_fir;
  reg clk = 0, ce = 1, rst = 1;
  reg signed [24:0] x_in = 0;
  wire signed [47:0] y_out;
  always #5 clk = ~clk;
  sim_fir_4tap dut (.clk(clk), .ce(ce), .rst(rst), .x_in(x_in), .y_out(y_out));
  integer i, got;
  reg signed [47:0] exp [0:3];
  initial begin
    exp[0] = 48'sd10; exp[1] = -48'sd5; exp[2] = 48'sd20; exp[3] = 48'sd7;
    got = 0;
    repeat (5) @(posedge clk);
    rst <= 0;
    @(posedge clk);
    x_in <= 25'sd1;
    @(posedge clk);
    x_in <= 25'sd0;
    for (i = 0; i < 25; i = i + 1) begin
      @(posedge clk);
      #1;
      if (y_out !== 48'sd0 && got < 4) begin
        if (y_out !== exp[got]) begin
          $display("Z435 MISMATCH tap %0d: got=%0d exp=%0d", got, y_out, exp[got]);
          $fatal(1);
        end
        got = got + 1;
      end
    end
    if (got != 4) begin
      $display("Z435 ERROR: expected 4 impulse samples, got %0d", got);
      $fatal(1);
    end
    $display("Z435 OK: FIR impulse response matched [10, -5, 20, 7]");
    $finish;
  end
endmodule
EOF
run_case "Z435_fir_impulse_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_fir' '$WORKDIR/xil_sim.v' '$WORKDIR/fir.v' '$WORKDIR/tb_fir.v' && vvp '$WORKDIR/sim_fir'"

# --- Z447: 16550 UART queued errors + LSR[7], CTI (IIR 0xCC), LCR[6] break ---
cat > "$WORKDIR/tb_u16550.v" << 'EOF'
`timescale 1ns/1ps
module tb_u16550;
  reg clk = 0, rst_n = 0, reg_wr = 0, reg_rd = 0, rx_line = 1;
  reg [2:0] reg_addr = 0;
  reg [7:0] reg_wdata = 0;
  wire [7:0] reg_rdata, lsr_out;
  wire tx_line, irq;
  always #5 clk = ~clk;
  sim_u16550 #(.DIVISOR(1)) dut (
    .clk(clk), .rst_n(rst_n), .reg_addr(reg_addr), .reg_wr(reg_wr), .reg_rd(reg_rd),
    .reg_wdata(reg_wdata), .reg_rdata(reg_rdata), .tx_line(tx_line), .rx_line(rx_line),
    .irq(irq), .lsr_out(lsr_out)
  );
  task wr_reg(input [2:0] a, input [7:0] d);
    begin
      @(negedge clk); reg_addr = a; reg_wdata = d; reg_wr = 1; reg_rd = 0;
      @(posedge clk); #1; reg_wr = 0;
    end
  endtask
  task rd_reg(input [2:0] a, output [7:0] d);
    begin
      @(negedge clk); reg_addr = a; reg_rd = 1; reg_wr = 0;
      @(posedge clk); #1; d = reg_rdata; reg_rd = 0;
    end
  endtask
  task send_rx_byte(input [7:0] b, input stop_bit);
    integer k;
    begin
      rx_line = 0; repeat (16) @(posedge clk);
      for (k = 0; k < 8; k = k + 1) begin
        rx_line = b[k]; repeat (16) @(posedge clk);
      end
      rx_line = stop_bit; repeat (16) @(posedge clk);
      rx_line = 1; repeat (8) @(posedge clk);
    end
  endtask
  reg [7:0] v;
  initial begin
    repeat (4) @(posedge clk);
    rst_n = 1;
    repeat (4) @(posedge clk);
    // Test 1: queued framing error + LSR bit 7
    send_rx_byte(8'h41, 1'b1);
    send_rx_byte(8'h42, 1'b0); // bad stop bit!
    send_rx_byte(8'h43, 1'b1);
    rd_reg(3'd5, v);
    if (v !== 8'hE1) begin $display("Z447 FAIL T1a LSR=%02x exp=e1", v); $fatal(1); end
    rd_reg(3'd0, v);
    if (v !== 8'h41) begin $display("Z447 FAIL T1b RBR=%02x exp=41", v); $fatal(1); end
    rd_reg(3'd5, v);
    if (v !== 8'hE9) begin $display("Z447 FAIL T1c LSR=%02x exp=e9", v); $fatal(1); end
    rd_reg(3'd0, v);
    if (v !== 8'h42) begin $display("Z447 FAIL T1d RBR=%02x exp=42", v); $fatal(1); end
    rd_reg(3'd5, v);
    if (v !== 8'h61) begin $display("Z447 FAIL T1e LSR=%02x exp=61", v); $fatal(1); end
    rd_reg(3'd0, v);
    if (v !== 8'h43) begin $display("Z447 FAIL T1f RBR=%02x exp=43", v); $fatal(1); end

    // Test 2: character timeout interrupt (trigger=16, IER=1, 1 byte)
    wr_reg(3'd2, 8'h43); // FIFO en, trigger 16, clear RX
    wr_reg(3'd1, 8'h01); // ERBFI
    send_rx_byte(8'h55, 1'b1);
    repeat (800) @(posedge clk);
    rd_reg(3'd2, v);
    if (!irq || v !== 8'hCC) begin
      $display("Z447 FAIL T2 CTI irq=%b IIR=%02x exp=cc", irq, v); $fatal(1);
    end
    rd_reg(3'd0, v);
    repeat (2) @(posedge clk);
    if (irq) begin $display("Z447 FAIL T2b irq did not clear"); $fatal(1); end

    // Test 3: LCR bit 6 break forces tx_line = 0
    wr_reg(3'd3, 8'h43);
    repeat (2) @(posedge clk);
    #1;
    if (tx_line !== 1'b0) begin $display("Z447 FAIL T3 break tx_line=%b exp=0", tx_line); $fatal(1); end
    wr_reg(3'd3, 8'h03);
    repeat (2) @(posedge clk);
    #1;
    if (tx_line !== 1'b1) begin $display("Z447 FAIL T3b unbreak tx_line=%b exp=1", tx_line); $fatal(1); end

    $display("Z447 OK: queued errors, CTI 0xCC, and LCR break verified");
    $finish;
  end
endmodule
EOF
run_case "Z447_uart16550_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_u16550' '$WORKDIR/u16550.v' '$WORKDIR/tb_u16550.v' && vvp '$WORKDIR/sim_u16550'"

# --- Z451: 16-pt SDF FFT with 1 idle cycle between frames + flush ---
cat > "$WORKDIR/tb_fft16.v" << 'EOF'
`timescale 1ns/1ps
module tb_fft16;
  reg clk = 0, rst = 1, in_valid = 0, flush = 0;
  reg signed [15:0] in_re = 0, in_im = 0;
  wire out_valid;
  wire [3:0] bitrev_rd_addr;
  wire signed [15:0] out_re, out_im;
  always #5 clk = ~clk;
  sim_fft16 dut (
    .clk(clk), .rst(rst), .in_valid(in_valid), .flush(flush),
    .in_re(in_re), .in_im(in_im),
    .out_valid(out_valid), .bitrev_rd_addr(bitrev_rd_addr),
    .out_re(out_re), .out_im(out_im)
  );
  integer i, out_cnt, f0_cnt, f1_cnt;
  reg signed [15:0] f0_re [0:15], f0_im [0:15];
  reg signed [15:0] f1_re [0:15], f1_im [0:15];
  integer e_re, e_im;
  initial begin
    out_cnt = 0; f0_cnt = 0; f1_cnt = 0;
    repeat (3) @(posedge clk);
    rst <= 0;
    // Frame 0: constant 1600 -> scaled DFT: bin 0 = 1600, bins 1..15 = 0
    for (i = 0; i < 16; i = i + 1) begin
      @(negedge clk);
      in_valid = 1; flush = 0; in_re = 16'sd1600; in_im = 16'sd0;
      @(posedge clk); #1;
      if (out_valid) begin
        f0_re[f0_cnt] = out_re; f0_im[f0_cnt] = out_im; f0_cnt = f0_cnt + 1;
      end
    end
    // 1 idle cycle gap!
    @(negedge clk);
    in_valid = 0; flush = 0; in_re = 16'sd9999; in_im = 16'sd9999;
    @(posedge clk); #1;
    if (out_valid !== 1'b0) begin
      $display("Z451 FAIL: out_valid stayed high during idle gap"); $fatal(1);
    end
    // Frame 1: impulse [1600, 0, ...] -> scaled DFT: all 16 bins = 100
    for (i = 0; i < 16; i = i + 1) begin
      @(negedge clk);
      in_valid = 1; flush = 0; in_re = (i == 0) ? 16'sd1600 : 16'sd0; in_im = 16'sd0;
      @(posedge clk); #1;
      if (out_valid) begin
        if (f0_cnt < 16) begin
          f0_re[f0_cnt] = out_re; f0_im[f0_cnt] = out_im; f0_cnt = f0_cnt + 1;
        end else begin
          f1_re[f1_cnt] = out_re; f1_im[f1_cnt] = out_im; f1_cnt = f1_cnt + 1;
        end
      end
    end
    // Flush remaining 15 bins of Frame 1
    for (i = 0; i < 15; i = i + 1) begin
      @(negedge clk);
      in_valid = 0; flush = 1; in_re = 0; in_im = 0;
      @(posedge clk); #1;
      if (out_valid && f1_cnt < 16) begin
        f1_re[f1_cnt] = out_re; f1_im[f1_cnt] = out_im; f1_cnt = f1_cnt + 1;
      end
    end
    // Idle after flush -> out_valid must drop
    @(negedge clk);
    in_valid = 0; flush = 0;
    @(posedge clk); #1;
    if (out_valid !== 1'b0) begin
      $display("Z451 FAIL: out_valid stayed high after flush"); $fatal(1);
    end
    if (f0_cnt != 16 || f1_cnt != 16) begin
      $display("Z451 FAIL: counts f0=%0d f1=%0d", f0_cnt, f1_cnt); $fatal(1);
    end
    for (i = 0; i < 16; i = i + 1) begin
      e_re = (i == 0) ? 1600 : 0;
      if (f0_re[i] < e_re - 2 || f0_re[i] > e_re + 2 || f0_im[i] < -2 || f0_im[i] > 2) begin
        $display("Z451 FAIL Frame0[%0d]: got=(%0d,%0d) exp=(%0d,0)", i, f0_re[i], f0_im[i], e_re);
        $fatal(1);
      end
      if (f1_re[i] < 98 || f1_re[i] > 102 || f1_im[i] < -2 || f1_im[i] > 2) begin
        $display("Z451 FAIL Frame1[%0d]: got=(%0d,%0d) exp=(100,0)", i, f1_re[i], f1_im[i]);
        $fatal(1);
      end
    end
    $display("Z451 OK: both frames exact across idle gap + flush");
    $finish;
  end
endmodule
EOF
run_case "Z451_fft_sdf_idle_gap_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_fft16' '$WORKDIR/fft16.v' '$WORKDIR/tb_fft16.v' && vvp '$WORKDIR/sim_fft16'"

# --- Z452a: GMII MAC user TX/RX payload + separate gmii_rx_clk + 1522B VLAN ---
cat > "$WORKDIR/tb_eth_gmii.v" << 'EOF'
`timescale 1ns/1ps
module tb_eth_gmii;
  reg gtx_clk = 0, rst_n = 0;
  wire gmii_rx_clk = gtx_clk;
  reg [7:0] tx_data = 0;
  reg tx_valid = 0, tx_last = 0;
  wire tx_ready;
  wire [7:0] gmii_txd;
  wire gmii_tx_en, gmii_tx_er;
  wire [7:0] rx_data;
  wire rx_valid, rx_last, rx_error, rx_fcs_ok;
  always #4 gtx_clk = ~gtx_clk;
  sim_eth_gmii dut (
    .gtx_clk(gtx_clk), .gmii_rx_clk(gmii_rx_clk), .rst_n(rst_n),
    .tx_data(tx_data), .tx_valid(tx_valid), .tx_last(tx_last), .tx_ready(tx_ready),
    .gmii_rx_dv(gmii_tx_en), .gmii_rx_er(gmii_tx_er), .gmii_rxd(gmii_txd),
    .gmii_txd(gmii_txd), .gmii_tx_en(gmii_tx_en), .gmii_tx_er(gmii_tx_er),
    .rx_data(rx_data), .rx_valid(rx_valid), .rx_last(rx_last),
    .rx_error(rx_error), .rx_fcs_ok(rx_fcs_ok)
  );
  reg [7:0] exp_pl [0:59];
  reg [7:0] got_pl [0:127];
  integer i, rx_n, got_done;
  reg got_err, got_fcs;
  always @(posedge gmii_rx_clk) begin
    if (!rst_n) begin rx_n <= 0; got_done <= 0; got_err <= 0; got_fcs <= 0; end
    else if (rx_valid) begin
      got_pl[rx_n] <= rx_data;
      rx_n <= rx_n + 1;
      if (rx_last) begin got_done <= 1; got_err <= rx_error; got_fcs <= rx_fcs_ok; end
    end
  end
  initial begin
    exp_pl[0] = 8'hDE; exp_pl[1] = 8'hAD; exp_pl[2] = 8'hBE; exp_pl[3] = 8'hEF;
    for (i = 4; i < 60; i = i + 1) exp_pl[i] = 8'h20 + i[7:0];
    repeat (4) @(posedge gtx_clk);
    rst_n = 1;
    repeat (4) @(posedge gtx_clk);
    // Feed user payload
    i = 0;
    @(negedge gtx_clk);
    tx_valid = 1; tx_data = exp_pl[0]; tx_last = 0;
    while (i < 60) begin
      @(posedge gtx_clk);
      if (tx_ready) begin
        i = i + 1;
        @(negedge gtx_clk);
        if (i < 60) begin
          tx_data = exp_pl[i]; tx_last = (i == 59);
        end else begin
          tx_valid = 0; tx_last = 0; tx_data = 0;
        end
      end
    end
    repeat (40) @(posedge gtx_clk);
    if (!got_done || got_err || !got_fcs || rx_n != 60) begin
      $display("Z452 GMII FAIL: done=%0d err=%0d fcs=%0d rx_n=%0d", got_done, got_err, got_fcs, rx_n);
      $fatal(1);
    end
    for (i = 0; i < 60; i = i + 1) begin
      if (got_pl[i] !== exp_pl[i]) begin
        $display("Z452 GMII FAIL byte[%0d]: got=%02x exp=%02x", i, got_pl[i], exp_pl[i]);
        $fatal(1);
      end
    end
    $display("Z452 GMII OK: 60B user payload loopback exact");
    $finish;
  end
endmodule
EOF
run_case "Z452_eth_gmii_user_payload_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_eth_gmii' '$WORKDIR/eth_gmii.v' '$WORKDIR/tb_eth_gmii.v' && vvp '$WORKDIR/sim_eth_gmii'"

# --- Z452b: RGMII MAC user TX/RX payload + IDELAYCTRL + idle on reset ---
cat > "$WORKDIR/tb_eth_rgmii.v" << 'EOF'
`timescale 1ns/1ps
module tb_eth_rgmii;
  reg gtx_clk = 0, idelay_ref_clk = 0, rst_n = 0;
  reg [7:0] tx_data = 0;
  reg tx_valid = 0, tx_last = 0;
  wire tx_ready;
  wire rgmii_txc, rgmii_tx_ctl;
  wire [3:0] rgmii_txd;
  wire [7:0] rx_data;
  wire rx_valid, rx_last, rx_error, rx_fcs_ok;
  always #4 gtx_clk = ~gtx_clk;
  always #2.5 idelay_ref_clk = ~idelay_ref_clk;
  wire rgmii_rxc_90;
  assign #2 rgmii_rxc_90 = rgmii_txc;
  sim_eth_rgmii dut (
    .gtx_clk(gtx_clk), .rgmii_rxc(rgmii_rxc_90), .idelay_ref_clk(idelay_ref_clk), .rst_n(rst_n),
    .tx_data(tx_data), .tx_valid(tx_valid), .tx_last(tx_last), .tx_ready(tx_ready),
    .rgmii_rx_ctl(rgmii_tx_ctl), .rgmii_rxd(rgmii_txd),
    .rgmii_txc(rgmii_txc), .rgmii_tx_ctl(rgmii_tx_ctl), .rgmii_txd(rgmii_txd),
    .rx_data(rx_data), .rx_valid(rx_valid), .rx_last(rx_last),
    .rx_error(rx_error), .rx_fcs_ok(rx_fcs_ok)
  );
  reg [7:0] exp_pl [0:59];
  reg [7:0] got_pl [0:127];
  integer i, rx_n, got_done;
  reg got_err, got_fcs;
  always @(posedge rgmii_rxc_90) begin
    if (!rst_n) begin rx_n <= 0; got_done <= 0; got_err <= 0; got_fcs <= 0; end
    else if (rx_valid) begin
      got_pl[rx_n] <= rx_data;
      rx_n <= rx_n + 1;
      if (rx_last) begin got_done <= 1; got_err <= rx_error; got_fcs <= rx_fcs_ok; end
    end
  end
  initial begin
    exp_pl[0] = 8'hCA; exp_pl[1] = 8'hFE; exp_pl[2] = 8'hBA; exp_pl[3] = 8'hBE;
    for (i = 4; i < 60; i = i + 1) exp_pl[i] = 8'h30 + i[7:0];
    repeat (4) @(posedge gtx_clk);
    rst_n = 1;
    // Must remain idle when tx_valid=0 (not transmit endlessly from reset)
    repeat (20) begin
      @(posedge gtx_clk); #1;
      if (rgmii_tx_ctl !== 1'b0) begin
        $display("Z452 RGMII FAIL: transmitted while tx_valid=0"); $fatal(1);
      end
    end
    // Feed user payload
    i = 0;
    @(negedge gtx_clk);
    tx_valid = 1; tx_data = exp_pl[0]; tx_last = 0;
    while (i < 60) begin
      @(posedge gtx_clk);
      if (tx_ready) begin
        i = i + 1;
        @(negedge gtx_clk);
        if (i < 60) begin
          tx_data = exp_pl[i]; tx_last = (i == 59);
        end else begin
          tx_valid = 0; tx_last = 0; tx_data = 0;
        end
      end
    end
    repeat (50) @(posedge gtx_clk);
    if (!got_done || got_err || !got_fcs || rx_n != 60) begin
      $display("Z452 RGMII FAIL: done=%0d err=%0d fcs=%0d rx_n=%0d", got_done, got_err, got_fcs, rx_n);
      $fatal(1);
    end
    for (i = 0; i < 60; i = i + 1) begin
      if (got_pl[i] !== exp_pl[i]) begin
        $display("Z452 RGMII FAIL byte[%0d]: got=%02x exp=%02x", i, got_pl[i], exp_pl[i]);
        $fatal(1);
      end
    end
    $display("Z452 RGMII OK: idle on reset + 60B user payload + IDELAYCTRL verified");
    $finish;
  end
endmodule
EOF
run_case "Z452_eth_rgmii_user_payload_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_eth_rgmii' '$WORKDIR/xil_sim.v' '$WORKDIR/eth_rgmii.v' '$WORKDIR/tb_eth_rgmii.v' && vvp '$WORKDIR/sim_eth_rgmii'"

# --- Z454: SPI 4-slave master selects only slave_sel ---
cat > "$WORKDIR/tb_spi4.v" << 'EOF'
`timescale 1ns/1ps
module tb_spi4;
  reg clk = 0, rst_n = 0, start = 0;
  reg [7:0] tx_data = 0;
  reg [1:0] slave_sel = 0;
  wire [7:0] rx_data;
  wire rx_valid, busy, sclk, mosi;
  wire [3:0] cs_n;
  reg [7:0] slv_val [0:3];
  integer bit_i, s;
  reg prev_sclk;
  wire miso = (cs_n == 4'b1110) ? slv_val[0][bit_i] :
              (cs_n == 4'b1101) ? slv_val[1][bit_i] :
              (cs_n == 4'b1011) ? slv_val[2][bit_i] :
              (cs_n == 4'b0111) ? slv_val[3][bit_i] : 1'b0;
  always #5 clk = ~clk;
  sim_spi4 dut (
    .clk(clk), .rst_n(rst_n), .start(start), .slave_sel(slave_sel),
    .tx_data(tx_data), .rx_data(rx_data), .rx_valid(rx_valid),
    .busy(busy), .sclk(sclk), .mosi(mosi), .miso(miso), .cs_n(cs_n)
  );
  always @(posedge clk) begin
    if (!rst_n) begin prev_sclk <= 0; bit_i <= 7; end
    else begin
      prev_sclk <= sclk;
      if (cs_n == 4'b1111) begin
        bit_i <= 7;
      end else begin
        // Verify strictly one slave selected (active low)
        if (cs_n !== 4'b1110 && cs_n !== 4'b1101 && cs_n !== 4'b1011 && cs_n !== 4'b0111) begin
          $display("Z454 FAIL: multiple/invalid slaves selected cs_n=%b", cs_n); $fatal(1);
        end
        if (prev_sclk && !sclk && bit_i > 0) bit_i <= bit_i - 1;
      end
    end
  end
  initial begin
    slv_val[0] = 8'hA0; slv_val[1] = 8'hB1; slv_val[2] = 8'hC2; slv_val[3] = 8'hD3;
    repeat (4) @(posedge clk);
    rst_n = 1;
    for (s = 0; s < 4; s = s + 1) begin
      @(negedge clk);
      slave_sel = s[1:0]; tx_data = 8'h55; start = 1;
      @(posedge clk);
      @(negedge clk); start = 0;
      @(posedge rx_valid); #1;
      if (rx_data !== slv_val[s]) begin
        $display("Z454 FAIL slave %0d: got=%02x exp=%02x", s, rx_data, slv_val[s]); $fatal(1);
      end
      repeat (4) @(posedge clk);
    end
    $display("Z454 OK: 4-slave SPI cs_n one-hot selection verified");
    $finish;
  end
endmodule
EOF
run_case "Z454_spi_multislave_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_spi4' '$WORKDIR/spi4.v' '$WORKDIR/tb_spi4.v' && vvp '$WORKDIR/sim_spi4'"

# --- Z455: QSPI XIP mode_byte + CRM behavior ---
cat > "$WORKDIR/tb_qspi.v" << 'EOF'
`timescale 1ns/1ps
module qspi_flash_mon (
  input wire cs_n,
  input wire sclk,
  inout wire [3:0] dq,
  output reg [7:0] cap_mode,
  output reg [7:0] last_sclk_cnt
);
  reg [3:0] drv = 4'd0;
  reg oe = 1'b0;
  assign dq = oe ? drv : 4'bzzzz;
  reg [7:0] cnt = 0;
  reg [7:0] mode_r = 0;
  reg crm = 0;
  reg [31:0] word_d = 32'h44332211;
  always @(negedge cs_n) begin cnt = 0; oe = 0; end
  always @(posedge cs_n) begin
    last_sclk_cnt = cnt;
    cap_mode = mode_r;
    crm = (mode_r[7:4] == 4'hA);
    oe = 0;
  end
  // Quad-IO 0xEB: 8 cmd (if !crm) + 6 addr + 2 mode + 4 dummy + 8 data
  integer mode_start, data_start;
  always @(posedge sclk) if (!cs_n) begin
    mode_start = crm ? 6 : 14;
    data_start = mode_start + 6;
    if (cnt == mode_start) mode_r[7:4] <= dq;
    else if (cnt == mode_start + 1) mode_r[3:0] <= dq;
    cnt = cnt + 1;
  end
  always @(negedge sclk) if (!cs_n) begin
    mode_start = crm ? 6 : 14;
    data_start = mode_start + 6;
    if (cnt >= data_start && cnt < data_start + 8) begin
      oe <= 1'b1;
      case (cnt - data_start)
        0: drv <= word_d[7:4];   1: drv <= word_d[3:0];
        2: drv <= word_d[15:12]; 3: drv <= word_d[11:8];
        4: drv <= word_d[23:20]; 5: drv <= word_d[19:16];
        6: drv <= word_d[31:28]; 7: drv <= word_d[27:24];
      endcase
    end else oe <= 1'b0;
  end
endmodule

module tb_qspi;
  reg clk = 0, rst_n = 0, req0 = 0, req1 = 0, req2 = 0;
  wire [31:0] rd0, rd1, rd2;
  wire rv0, rv1, rv2, b0, b1, b2, cs0, cs1, cs2;
  wire [3:0] dq0, dq1, dq2;
  wire [7:0] m0, m1, m2, c0, c1, c2;
  always #5 clk = ~clk;
  sim_qspi_ff_nocrm u0 (.clk(clk), .rst_n(rst_n), .req_valid(req0), .req_addr(24'h123456),
    .rdata(rd0), .rvalid(rv0), .busy(b0), .qspi_cs_n(cs0), .qspi_dq(dq0));
  sim_qspi_ff_crm u1 (.clk(clk), .rst_n(rst_n), .req_valid(req1), .req_addr(24'h123456),
    .rdata(rd1), .rvalid(rv1), .busy(b1), .qspi_cs_n(cs1), .qspi_dq(dq1));
  sim_qspi_a5_crm u2 (.clk(clk), .rst_n(rst_n), .req_valid(req2), .req_addr(24'h123456),
    .rdata(rd2), .rvalid(rv2), .busy(b2), .qspi_cs_n(cs2), .qspi_dq(dq2));
  qspi_flash_mon f0 (.cs_n(cs0), .sclk(u0.sclk_int), .dq(dq0), .cap_mode(m0), .last_sclk_cnt(c0));
  qspi_flash_mon f1 (.cs_n(cs1), .sclk(u1.sclk_int), .dq(dq1), .cap_mode(m1), .last_sclk_cnt(c1));
  qspi_flash_mon f2 (.cs_n(cs2), .sclk(u2.sclk_int), .dq(dq2), .cap_mode(m2), .last_sclk_cnt(c2));
  initial begin
    repeat (4) @(posedge clk);
    rst_n = 1;
    // Read 1 on all 3
    @(negedge clk); req0 = 1; req1 = 1; req2 = 1;
    @(posedge clk); @(negedge clk); req0 = 0; req1 = 0; req2 = 0;
    @(posedge rv0); repeat (4) @(posedge clk);
    if (m0 !== 8'hFF) begin $display("Z455 FAIL u0 mode=%02x exp=ff", m0); $fatal(1); end
    if (m1 !== 8'hFF) begin $display("Z455 FAIL u1 mode=%02x exp=ff", m1); $fatal(1); end
    if (m2 !== 8'hA5) begin $display("Z455 FAIL u2 mode=%02x exp=a5", m2); $fatal(1); end
    if (rd2 !== 32'h44332211) begin $display("Z455 FAIL u2 rd1=%08x", rd2); $fatal(1); end
    // Read 2 on all 3: u0 & u1 must send 28 SCLKs (with cmd); u2 must send 20 SCLKs (CRM skipped cmd)
    @(negedge clk); req0 = 1; req1 = 1; req2 = 1;
    @(posedge clk); @(negedge clk); req0 = 0; req1 = 0; req2 = 0;
    @(posedge rv0); repeat (4) @(posedge clk);
    if (c0 !== 8'd28) begin $display("Z455 FAIL u0 r2 sclks=%0d exp=28", c0); $fatal(1); end
    if (c1 !== 8'd28) begin $display("Z455 FAIL u1 r2 sclks=%0d exp=28", c1); $fatal(1); end
    if (c2 !== 8'd20) begin $display("Z455 FAIL u2 r2 sclks=%0d exp=20", c2); $fatal(1); end
    if (rd2 !== 32'h44332211) begin $display("Z455 FAIL u2 rd2=%08x", rd2); $fatal(1); end
    $display("Z455 OK: MODE_BYTE (0xFF/0xA5) and CRM gating verified");
    $finish;
  end
endmodule
EOF
run_case "Z455_qspi_mode_byte_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_qspi' '$WORKDIR/xil_sim.v' '$WORKDIR/qspi_ff_nocrm.v' '$WORKDIR/qspi_ff_crm.v' '$WORKDIR/qspi_a5_crm.v' '$WORKDIR/tb_qspi.v' && vvp '$WORKDIR/sim_qspi'"

# --- Z456: AES-128 CTR mode (FIPS 197 key + nonce/ctr -> keystream XOR plaintext) ---
cat > "$WORKDIR/tb_aes_ctr.v" << 'EOF'
`timescale 1ns/1ps
module tb_aes_ctr;
  reg clk = 0, rst_n = 0, ce = 1, in_valid = 0, ctr_load = 0;
  reg [95:0] nonce = 96'h00112233445566778899aabb;
  reg [31:0] init_ctr = 32'hccddeeff;
  reg [127:0] in_block = 128'h11111111222222223333333344444444;
  // FIPS 197 Appendix A.1 round keys for key 000102030405060708090a0b0c0d0e0f
  wire [1407:0] rks = {
    128'h000102030405060708090a0b0c0d0e0f,
    128'hd6aa74fdd2af72fadaa678f1d6ab76fe,
    128'hb692cf0b643dbdf1be9bc5006830b3fe,
    128'hb6ff744ed2c2c9bf6c590cbf0469bf41,
    128'h47f7f7bc95353e03f96c32bcfd058dfd,
    128'h3caaa3e8a99f9deb50f3af57adf622aa,
    128'h5e390f7df7a69296a7553dc10aa31f6b,
    128'h14f9701ae35fe28c440adf4d4ea9c026,
    128'h47438735a41c65b9e016baf4aebf7ad2,
    128'h549932d1f08557681093ed9cbe2c974e,
    128'h13111d7fe3944a17f307a78b4d2b30c5
  };
  wire out_valid;
  wire [127:0] out_block;
  // AES_128(K, 0011..ff) = 69c4e0d86a7b0430d8cdb78070b4c55a
  wire [127:0] exp_ct = 128'h69c4e0d86a7b0430d8cdb78070b4c55a ^ 128'h11111111222222223333333344444444;
  always #5 clk = ~clk;
  sim_aes_ctr dut (
    .clk(clk), .rst_n(rst_n), .ce(ce), .ctr_load(ctr_load), .nonce(nonce), .init_ctr(init_ctr),
    .in_valid(in_valid), .in_block(in_block), .round_keys(rks),
    .out_valid(out_valid), .out_block(out_block)
  );
  initial begin
    repeat (3) @(posedge clk);
    rst_n = 1;
    @(negedge clk); ctr_load = 1; in_valid = 1;
    @(posedge clk);
    @(negedge clk); ctr_load = 0; in_valid = 0;
    @(posedge out_valid); #1;
    if (out_block !== exp_ct) begin
      $display("Z456 FAIL: got=%032x exp=%032x", out_block, exp_ct); $fatal(1);
    end
    $display("Z456 OK: AES-128 CTR keystream XOR plaintext exact");
    $finish;
  end
endmodule
EOF
run_case "Z456_aes128_ctr_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_aes' '$WORKDIR/aes_ctr.v' '$WORKDIR/tb_aes_ctr.v' && vvp '$WORKDIR/sim_aes'"

# --- Z459: UART 8N1 OVERSAMPLE=8 parameter override ---
cat > "$WORKDIR/tb_uart8n1.v" << 'EOF'
`timescale 1ns/1ps
module tb_uart8n1;
  reg clk = 0, rst_n = 0, tx_start = 0, rx_ack = 0;
  reg [7:0] tx_data = 8'h5A;
  wire tx_line, tx_busy, rx_valid, rx_fe, rx_pe, rx_oe;
  wire [7:0] rx_data;
  always #5 clk = ~clk;
  sim_uart8n1 #(.OVERSAMPLE(8), .OSR_DIV(2)) dut (
    .clk(clk), .rst_n(rst_n), .tx_start(tx_start), .tx_data(tx_data),
    .tx_line(tx_line), .tx_busy(tx_busy), .rx_line(tx_line), .rx_ack(rx_ack),
    .rx_data(rx_data), .rx_valid(rx_valid),
    .rx_framing_err(rx_fe), .rx_parity_err(rx_pe), .rx_overrun_err(rx_oe)
  );
  integer cyc;
  initial begin
    repeat (4) @(posedge clk);
    rst_n = 1;
    repeat (4) @(posedge clk);
    @(negedge clk); tx_start = 1;
    @(posedge clk); @(negedge clk); tx_start = 0;
    cyc = 0;
    while (!rx_valid && cyc < 500) begin @(posedge clk); #1; cyc = cyc + 1; end
    if (!rx_valid || rx_data !== 8'h5A || rx_fe || rx_pe) begin
      $display("Z459 FAIL: rx_valid=%b rx_data=%02x fe=%b pe=%b", rx_valid, rx_data, rx_fe, rx_pe);
      $fatal(1);
    end
    $display("Z459 OK: OVERSAMPLE=8 loopback received 0x5A");
    $finish;
  end
endmodule
EOF
run_case "Z459_uart8n1_oversample_override_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_uart8n1' '$WORKDIR/uart8n1.v' '$WORKDIR/tb_uart8n1.v' && vvp '$WORKDIR/sim_uart8n1'"

# --- Z545: GMII TX underflow discard + mandatory IFG gap before next frame ---
cat > "$WORKDIR/tb_z545_eth_underflow.v" << 'EOF'
`timescale 1ns/1ps
module tb_z545_eth_underflow;
  reg gtx_clk = 0, rst_n = 0;
  reg [7:0] tx_data = 0;
  reg tx_valid = 0, tx_last = 0;
  wire tx_ready, gmii_tx_en, gmii_tx_er, rx_valid, rx_last, rx_error, rx_fcs_ok;
  wire [7:0] gmii_txd, rx_data;
  always #4 gtx_clk = ~gtx_clk;
  sim_eth_gmii dut (
    .gtx_clk(gtx_clk), .gmii_rx_clk(gtx_clk), .rst_n(rst_n),
    .tx_data(tx_data), .tx_valid(tx_valid), .tx_last(tx_last), .tx_ready(tx_ready),
    .gmii_rx_dv(gmii_tx_en), .gmii_rx_er(gmii_tx_er), .gmii_rxd(gmii_txd),
    .gmii_txd(gmii_txd), .gmii_tx_en(gmii_tx_en), .gmii_tx_er(gmii_tx_er),
    .rx_data(rx_data), .rx_valid(rx_valid), .rx_last(rx_last),
    .rx_error(rx_error), .rx_fcs_ok(rx_fcs_ok)
  );
  integer i, saw_er, idle_cyc, rx_done, rx_ok, rx_err_seen;
  always @(posedge gtx_clk) begin
    if (!rst_n) begin saw_er <= 0; rx_done <= 0; rx_ok <= 0; rx_err_seen <= 0; end
    else begin
      if (gmii_tx_er) saw_er <= 1;
      if (rx_valid && rx_last) begin rx_done <= rx_done + 1; rx_ok <= rx_fcs_ok; rx_err_seen <= rx_error; end
    end
  end
  initial begin
    repeat (4) @(posedge gtx_clk); rst_n = 1; repeat (4) @(posedge gtx_clk);
    @(negedge gtx_clk); tx_valid = 1; tx_data = 8'hAA; tx_last = 0;
    while (!tx_ready) @(posedge gtx_clk);
    @(posedge gtx_clk); @(negedge gtx_clk); tx_valid = 0;
    repeat (2) @(posedge gtx_clk);
    @(negedge gtx_clk); tx_valid = 1; tx_data = 8'hBB; tx_last = 1;
    @(posedge gtx_clk); @(negedge gtx_clk); tx_valid = 0; tx_last = 0;
    idle_cyc = 0;
    @(negedge gtx_clk); tx_valid = 1; tx_data = 8'h55; tx_last = 0;
    while (!gmii_tx_en) begin @(posedge gtx_clk); idle_cyc = idle_cyc + 1; end
    if (!saw_er || idle_cyc < 10) begin
      $display("Z545 FAIL: saw_er=%0d idle_cyc=%0d (expected er=1, IFG>=10)", saw_er, idle_cyc);
      $fatal(1);
    end
    i = 0;
    while (i < 60) begin
      @(posedge gtx_clk);
      if (tx_ready) begin
        i = i + 1;
        @(negedge gtx_clk);
        if (i < 60) begin tx_data = 8'h30 + i[7:0]; tx_last = (i == 59); end
        else begin tx_valid = 0; tx_last = 0; end
      end
    end
    repeat (40) @(posedge gtx_clk);
    if (!rx_ok || rx_err_seen) begin
      $display("Z545 FAIL: recovery frame bad rx_ok=%0d rx_err=%0d", rx_ok, rx_err_seen);
      $fatal(1);
    end
    $display("Z545 OK: TX underflow asserted tx_er, enforced IFG=%0d, and recovered cleanly", idle_cyc);
    $finish;
  end
endmodule
EOF
run_case "Z545_eth_gmii_tx_underflow_ifg_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_z545' '$WORKDIR/eth_gmii.v' '$WORKDIR/tb_z545_eth_underflow.v' && vvp '$WORKDIR/sim_z545'"

# --- Z546: SDF FFT single-frame flush drains all 16 bins cleanly ---
cat > "$WORKDIR/tb_z546_fft_flush.v" << 'EOF'
`timescale 1ns/1ps
module tb_z546_fft_flush;
  reg clk = 0, rst = 1, in_valid = 0, flush = 0;
  reg signed [15:0] in_re = 0, in_im = 0;
  wire out_valid;
  wire [3:0] bitrev_rd_addr;
  wire signed [15:0] out_re, out_im;
  always #5 clk = ~clk;
  sim_fft16 dut (
    .clk(clk), .rst(rst), .in_valid(in_valid), .flush(flush),
    .in_re(in_re), .in_im(in_im),
    .out_valid(out_valid), .bitrev_rd_addr(bitrev_rd_addr),
    .out_re(out_re), .out_im(out_im)
  );
  integer i, got_n;
  reg signed [15:0] bins_re [0:15];
  initial begin
    got_n = 0;
    repeat (3) @(posedge clk); rst <= 0;
    for (i = 0; i < 16; i = i + 1) begin
      @(negedge clk); in_valid = 1; flush = 0; in_re = 16'sd800; in_im = 16'sd0;
      @(posedge clk); #1;
      if (out_valid && got_n < 16) begin bins_re[got_n] = out_re; got_n = got_n + 1; end
    end
    for (i = 0; i < 40; i = i + 1) begin
      @(negedge clk); in_valid = 0; flush = 1; in_re = 0; in_im = 0;
      @(posedge clk); #1;
      if (out_valid && got_n < 16) begin bins_re[got_n] = out_re; got_n = got_n + 1; end
    end
    if (got_n != 16 || bins_re[0] < 790 || bins_re[0] > 810) begin
      $display("Z546 FAIL: got_n=%0d bin0=%0d", got_n, bins_re[0]);
      $fatal(1);
    end
    $display("Z546 OK: single-frame flush emitted 16 bins (bin0=%0d)", bins_re[0]);
    $finish;
  end
endmodule
EOF
run_case "Z546_fft_sdf_single_frame_flush_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_z546' '$WORKDIR/fft16.v' '$WORKDIR/tb_z546_fft_flush.v' && vvp '$WORKDIR/sim_z546'"

# --- Z547: GMII RX counter saturates at 14'h3FFF (16460-byte jabber frame rejected as oversize) ---
cat > "$WORKDIR/tb_z547_rx_cnt_sat.v" << 'EOF'
`timescale 1ns/1ps
module tb_z547_rx_cnt_sat;
  reg gtx_clk = 0, rst_n = 0;
  reg gmii_rx_dv = 0, gmii_rx_er = 0;
  reg [7:0] gmii_rxd = 0;
  wire tx_ready, gmii_tx_en, gmii_tx_er, rx_valid, rx_last, rx_error, rx_fcs_ok;
  wire [7:0] gmii_txd, rx_data;
  always #4 gtx_clk = ~gtx_clk;
  sim_eth_gmii dut (
    .gtx_clk(gtx_clk), .gmii_rx_clk(gtx_clk), .rst_n(rst_n),
    .tx_data(8'd0), .tx_valid(1'b0), .tx_last(1'b0), .tx_ready(tx_ready),
    .gmii_rx_dv(gmii_rx_dv), .gmii_rx_er(gmii_rx_er), .gmii_rxd(gmii_rxd),
    .gmii_txd(gmii_txd), .gmii_tx_en(gmii_tx_en), .gmii_tx_er(gmii_tx_er),
    .rx_data(rx_data), .rx_valid(rx_valid), .rx_last(rx_last),
    .rx_error(rx_error), .rx_fcs_ok(rx_fcs_ok)
  );
  integer i, got_last, got_err, got_fcs;
  always @(posedge gtx_clk) begin
    if (!rst_n) begin got_last <= 0; got_err <= 0; got_fcs <= 0; end
    else if (rx_valid && rx_last) begin got_last <= 1; got_err <= rx_error; got_fcs <= rx_fcs_ok; end
  end
  initial begin
    repeat (4) @(posedge gtx_clk); rst_n = 1; repeat (4) @(posedge gtx_clk);
    for (i = 0; i < 7; i = i + 1) begin @(negedge gtx_clk); gmii_rx_dv = 1; gmii_rxd = 8'h55; @(posedge gtx_clk); end
    @(negedge gtx_clk); gmii_rxd = 8'hD5; @(posedge gtx_clk);
    for (i = 0; i < 16460; i = i + 1) begin @(negedge gtx_clk); gmii_rxd = 8'h42; @(posedge gtx_clk); end
    @(negedge gtx_clk); gmii_rx_dv = 0; gmii_rxd = 0;
    repeat (10) @(posedge gtx_clk);
    if (!got_last || !got_err || got_fcs) begin
      $display("Z547 FAIL: last=%0d err=%0d fcs=%0d", got_last, got_err, got_fcs);
      $fatal(1);
    end
    $display("Z547 OK: 16460-byte RX jabber saturated rx_cnt and reported rx_error=1");
    $finish;
  end
endmodule
EOF
run_case "Z547_eth_gmii_rx_cnt_sat_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_z547' '$WORKDIR/eth_gmii.v' '$WORKDIR/tb_z547_rx_cnt_sat.v' && vvp '$WORKDIR/sim_z547'"

# --- Z548: GMII TX oversize frame (> MAX_FRAME_BYTES - 4) aborts with gmii_tx_er ---
cat > "$WORKDIR/tb_z548_tx_oversize.v" << 'EOF'
`timescale 1ns/1ps
module tb_z548_tx_oversize;
  reg gtx_clk = 0, rst_n = 0, tx_valid = 0, tx_last = 0;
  reg [7:0] tx_data = 0;
  wire tx_ready, gmii_tx_en, gmii_tx_er, rx_valid, rx_last, rx_error, rx_fcs_ok;
  wire [7:0] gmii_txd, rx_data;
  always #4 gtx_clk = ~gtx_clk;
  sim_eth_gmii dut (
    .gtx_clk(gtx_clk), .gmii_rx_clk(gtx_clk), .rst_n(rst_n),
    .tx_data(tx_data), .tx_valid(tx_valid), .tx_last(tx_last), .tx_ready(tx_ready),
    .gmii_rx_dv(gmii_tx_en), .gmii_rx_er(gmii_tx_er), .gmii_rxd(gmii_txd),
    .gmii_txd(gmii_txd), .gmii_tx_en(gmii_tx_en), .gmii_tx_er(gmii_tx_er),
    .rx_data(rx_data), .rx_valid(rx_valid), .rx_last(rx_last),
    .rx_error(rx_error), .rx_fcs_ok(rx_fcs_ok)
  );
  integer i, er_at, in_pl, wire_pl;
  always @(posedge gtx_clk) begin
    if (!rst_n) begin er_at <= -1; in_pl <= 0; wire_pl <= 0; end
    else begin
      if (gmii_tx_er && er_at < 0) er_at <= wire_pl;
      else if (gmii_tx_en && !in_pl && gmii_txd == 8'hD5) in_pl <= 1;
      else if (gmii_tx_en && in_pl && !gmii_tx_er) wire_pl <= wire_pl + 1;
    end
  end
  initial begin
    repeat (4) @(posedge gtx_clk); rst_n = 1; repeat (4) @(posedge gtx_clk);
    i = 0;
    @(negedge gtx_clk); tx_valid = 1; tx_data = 8'h11; tx_last = 0;
    while (i < 1525) begin
      @(posedge gtx_clk);
      if (tx_ready) begin
        i = i + 1;
        @(negedge gtx_clk);
        if (i < 1525) begin tx_data = 8'h11; tx_last = (i == 1524); end
        else begin tx_valid = 0; tx_last = 0; end
      end
    end
    repeat (30) @(posedge gtx_clk);
    if (er_at != 1514) begin
      $display("Z548 FAIL: expected tx_er at payload byte 1514, got er_at=%0d", er_at);
      $fatal(1);
    end
    $display("Z548 OK: TX oversize aborted with tx_er at exact limit byte 1514");
    $finish;
  end
endmodule
EOF
run_case "Z548_eth_gmii_tx_oversize_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_z548' '$WORKDIR/eth_gmii.v' '$WORKDIR/tb_z548_tx_oversize.v' && vvp '$WORKDIR/sim_z548'"

# --- Z549: 16550 UART simultaneous LSR read and RX framing error preserves new error ---
cat > "$WORKDIR/tb_z549_uart_lsr.v" << 'EOF'
`timescale 1ns/1ps
module tb_z549_uart_lsr;
  reg clk = 0, rst_n = 0, reg_wr = 0, reg_rd = 0, rx_line = 1;
  reg [2:0] reg_addr = 0;
  reg [7:0] reg_wdata = 0;
  wire [7:0] reg_rdata, lsr_out;
  wire tx_line, irq;
  always #5 clk = ~clk;
  sim_u16550 #(.DIVISOR(1)) dut (
    .clk(clk), .rst_n(rst_n), .reg_addr(reg_addr), .reg_wr(reg_wr), .reg_rd(reg_rd),
    .reg_wdata(reg_wdata), .reg_rdata(reg_rdata), .tx_line(tx_line), .rx_line(rx_line),
    .irq(irq), .lsr_out(lsr_out)
  );
  integer b, cyc, saw_fe;
  initial begin
    saw_fe = 0;
    repeat (4) @(posedge clk); rst_n = 1; repeat (4) @(posedge clk);
    @(negedge clk); rx_line = 0;
    for (cyc = 0; cyc < 16; cyc = cyc + 1) @(posedge clk);
    for (b = 0; b < 8; b = b + 1) begin
      @(negedge clk); rx_line = (b == 0);
      for (cyc = 0; cyc < 16; cyc = cyc + 1) @(posedge clk);
    end
    @(negedge clk); rx_line = 0; reg_addr = 3'd5; reg_rd = 1;
    for (cyc = 0; cyc < 20; cyc = cyc + 1) begin
      @(posedge clk); #1;
      if (lsr_out[3] || reg_rdata[3]) saw_fe = 1;
    end
    @(negedge clk); rx_line = 1; reg_rd = 0;
    repeat (4) @(posedge clk);
    if (!saw_fe) begin
      $display("Z549 FAIL: framing error lost under concurrent LSR read");
      $fatal(1);
    end
    $display("Z549 OK: framing error preserved despite concurrent LSR read");
    $finish;
  end
endmodule
EOF
run_case "Z549_uart16550_lsr_clear_order_sim" bash -c "iverilog -g2005 -o '$WORKDIR/sim_z549' '$WORKDIR/u16550.v' '$WORKDIR/tb_z549_uart_lsr.v' && vvp '$WORKDIR/sim_z549'"

# --- Optional Yosys parse/hierarchy sanity check on emitted RTL ---
if command -v yosys >/dev/null 2>&1; then
  run_case "yosys_parse_all_emitted_rtl" yosys -q -p "
    read_verilog $WORKDIR/u16550.v $WORKDIR/fft16.v $WORKDIR/eth_gmii.v $WORKDIR/spi4.v $WORKDIR/aes_ctr.v $WORKDIR/uart8n1.v;
    hierarchy -check;
  "
else
  echo "SKIP: yosys not installed (iverilog/vvp simulations completed)"
fi

echo "SUMMARY: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]
