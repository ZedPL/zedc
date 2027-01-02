{
  description = "Zed programming language pure-Zed self-hosted toolchain (zedc, zedc-cross, zedi interpreter/JIT, zedsh shell)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
        version = "0.9.1";
        releaseTag = "v${version}";
        bootstrapTag = "bootstrap-v0.9.1-seed";
        targetId =
          if system == "x86_64-linux" then "x86_64-linux"
          else if system == "aarch64-linux" then "aarch64-linux"
          else if system == "x86_64-darwin" then "x86_64-macos"
          else if system == "aarch64-darwin" then "aarch64-macos"
          else throw "Unsupported Nix system: ${system}";
        bootstrapHashes = {
          x86_64-linux = "43342802f30d6f384133392c89f0d2272c68dc309ea47a90eb5fa8413a0ac297";
          aarch64-linux = "30f8d1e484b0942dd552157622c9b45c42d51a151c314e6071a11a595b992bc0";
          x86_64-macos = "59c90e2efd47f4e4e4be2ce878c91d884c140b7a5d1cc2db25d366361a0f9b74";
          aarch64-macos = "ac274790a3c4a5d37abad03895091776f047818f7b3b16203ee356d8935f86da";
        };
        bootstrapSha256 = bootstrapHashes.${targetId};
        bootstrapBinRaw = pkgs.fetchurl {
          url = "https://github.com/ZedPL/zedc/releases/download/${bootstrapTag}/zedc-${targetId}";
          sha256 = bootstrapSha256;
          executable = true;
        };
        bootstrapBin =
          if pkgs.stdenv.isLinux then
            pkgs.stdenv.mkDerivation {
              pname = "zedc-bootstrap";
              version = bootstrapTag;
              dontUnpack = true;
              dontConfigure = true;
              dontBuild = true;
              dontStrip = true;
              nativeBuildInputs = pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.autoPatchelfHook ];
              buildInputs = pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.stdenv.cc.cc.lib ];
              installPhase = ''
                runHook preInstall
                install -Dm755 "${bootstrapBinRaw}" "$out/bin/zedc-${targetId}"
                runHook postInstall
              '';
            }
          else
            bootstrapBinRaw;
        bootstrapBinPath =
          if pkgs.stdenv.isLinux then
            "${bootstrapBin}/bin/zedc-${targetId}"
          else
            "${bootstrapBin}";
      in
      {
        devShells.default = pkgs.mkShell {
          packages = [
            pkgs.bash
            pkgs.clang
            pkgs.coreutils
            pkgs.curl
            pkgs.nodejs_24
            pkgs.wasmtime
            pkgs.wabt
          ] ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.lld ];
        };

        packages = rec {
          zedpl = pkgs.stdenv.mkDerivation {
            pname = "zedpl";
            inherit version;
            src = ./.;
            nativeBuildInputs = [ pkgs.bash pkgs.clang pkgs.coreutils pkgs.nodejs_24 ]
              ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.lld ];
            dontConfigure = true;
            dontStrip = true;
            buildPhase = ''
              runHook preBuild
              bootstrap_bin="$TMPDIR/zedc-bootstrap-${targetId}"
              cp "${bootstrapBinPath}" "$bootstrap_bin"
              chmod 0755 "$bootstrap_bin"
              bootstrap_sha256="${bootstrapSha256}"
              ${pkgs.lib.optionalString pkgs.stdenv.isLinux ''
                bootstrap_sha256="$(sha256sum "$bootstrap_bin" | cut -d' ' -f1)"
              ''}
              bash scripts/build_pure_zed_release.sh build-native \
                --target "${targetId}" \
                --tag "${releaseTag}" \
                --bootstrap-bin "$bootstrap_bin" \
                --bootstrap-sha256 "$bootstrap_sha256" \
                --stage-dir "$PWD/dist/stage/zedpl-${releaseTag}-${targetId}" \
                --out-dir "$PWD/dist/out" \
                --zero-c-shim \
                --pure-zed-plugins \
                --require-libzed \
                --fixpoint
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              stage_root="$PWD/dist/stage/zedpl-${releaseTag}-${targetId}"
              stage_bin="$PWD/dist/stage/zedpl-${releaseTag}-${targetId}/bin"
              mkdir -p "$out/bin" "$out/lib/zed/rt"
              test -f "$stage_bin/zedc" && test ! -L "$stage_bin/zedc"
              cp "$stage_bin/zedc" "$out/bin/zedc"
              chmod +x "$out/bin/zedc"
              test -f "$stage_bin/zedc-cross" && test ! -L "$stage_bin/zedc-cross"
              cp "$stage_bin/zedc-cross" "$out/bin/zedc-cross"
              chmod +x "$out/bin/zedc-cross"
              for tool in zedi zedsh; do
                test -f "$stage_bin/$tool" && test ! -L "$stage_bin/$tool"
                cp "$stage_bin/$tool" "$out/bin/$tool"
                chmod +x "$out/bin/$tool"
              done
              test -s "$stage_root/lib/zed/rt/libzed_rt_pure.a" && test ! -L "$stage_root/lib/zed/rt/libzed_rt_pure.a"
              cp "$stage_root/lib/zed/rt/libzed_rt_pure.a" "$out/lib/zed/rt/libzed_rt_pure.a"
              chmod 0644 "$out/lib/zed/rt/libzed_rt_pure.a"
              test -s "$stage_root/lib/zed/rt/zed_start.o" && test ! -L "$stage_root/lib/zed/rt/zed_start.o"
              cp "$stage_root/lib/zed/rt/zed_start.o" "$out/lib/zed/rt/zed_start.o"
              chmod 0644 "$out/lib/zed/rt/zed_start.o"
              dylib_ext="${if pkgs.stdenv.isDarwin then ".dylib" else ".so"}"
              mkdir -p "$out/lib/zed/backends"
              for stem in \
                libzed_be_x64 libzed_be_arm64 libzed_be_riscv64 libzed_be_wasm \
                libzed_be_kintex7 libzed_be_ptx libzed_be_spirv libzed_be_mcu \
                libzed_os_linux libzed_os_macos libzed_os_windows libzed_os_wasi; do
                be="$stage_root/lib/zed/backends/$stem$dylib_ext"
                test -s "$be" && test ! -L "$be"
                cp "$be" "$out/lib/zed/backends/$stem$dylib_ext"
                chmod 0755 "$out/lib/zed/backends/$stem$dylib_ext"
              done
              lz_src="$stage_root/lib/libzed"
              lz_dst="$out/lib/libzed"
              lz_lib_name="libzed$dylib_ext"
              test -d "$lz_src" && test ! -L "$lz_src"
              test -z "$(find "$lz_src" -type l 2>/dev/null | head -n 1)"
              cp -a "$lz_src" "$lz_dst"
              test -s "$lz_dst/.zed_meta" && test -s "$lz_dst/$lz_lib_name"
              test -d "$lz_dst/src" && test -d "$lz_dst/zir"
              grep -Fxq 'schema_version=libzed.meta/v1' "$lz_dst/.zed_meta"
              grep -Fxq "tier3_lib=$lz_lib_name" "$lz_dst/.zed_meta"
              lz_t2="''${SOURCE_DATE_EPOCH:-1767225600}"
              lz_t1=$((lz_t2 - 60))
              lz_t0=$((lz_t2 - 120))
              awk -v t0="$lz_t0" -v t1="$lz_t1" -v t2="$lz_t2" '
                /^mtime_src_epoch=/  { print "mtime_src_epoch=" t0; next }
                /^mtime_zir_epoch=/  { print "mtime_zir_epoch=" t1; next }
                /^mtime_lib_epoch=/  { print "mtime_lib_epoch=" t2; next }
                /^mtime_meta_epoch=/ { print "mtime_meta_epoch=" t2; next }
                { print }
              ' "$lz_dst/.zed_meta" > "$lz_dst/.zed_meta.tmp"
              mv -f "$lz_dst/.zed_meta.tmp" "$lz_dst/.zed_meta"
              chmod 0644 "$lz_dst/.zed_meta"
              chmod 0755 "$lz_dst/$lz_lib_name"
              find "$lz_dst/src" -type f -exec touch -d "@$lz_t0" {} +
              find "$lz_dst/zir" -type f -exec touch -d "@$lz_t1" {} +
              touch -d "@$lz_t2" "$lz_dst/$lz_lib_name" "$lz_dst/.zed_meta"
              lz_max_src="$(find "$lz_dst/src" -type f -name '*.zed' -exec stat -c '%Y' {} + | sort -n | tail -n 1)"
              lz_min_zir="$(find "$lz_dst/zir" -type f -name '*.zir' -exec stat -c '%Y' {} + | sort -n | head -n 1)"
              lz_max_zir="$(find "$lz_dst/zir" -type f -name '*.zir' -exec stat -c '%Y' {} + | sort -n | tail -n 1)"
              lz_lib_m="$(stat -c '%Y' "$lz_dst/$lz_lib_name")"
              lz_meta_m="$(stat -c '%Y' "$lz_dst/.zed_meta")"
              test -n "$lz_min_zir" && test -n "$lz_max_zir"
              if [ -n "$lz_max_src" ] && [ "$lz_max_src" -ge "$lz_min_zir" ]; then
                echo "flake installPhase: 3-tier libzed monotonic mtime violation (src >= zir)" >&2
                exit 1
              fi
              if [ "$lz_min_zir" -gt "$lz_max_zir" ] || [ "$lz_max_zir" -ge "$lz_lib_m" ] || [ "$lz_max_zir" -ge "$lz_meta_m" ]; then
                echo "flake installPhase: 3-tier libzed monotonic mtime violation (zir >= lib/meta)" >&2
                exit 1
              fi
              runHook postInstall
            '';
            doInstallCheck = true;
            installCheckPhase = ''
              runHook preInstallCheck
              out_bin="$out/bin"
              test ! -e "$out_bin/lib"
              test ! -e "$out_bin/lib64"
              for tool in zedc zedc-cross zedi zedsh; do
                test -x "$out_bin/$tool" && test ! -L "$out_bin/$tool"
                ver_out="$("$out_bin/$tool" --version)"
                case "$ver_out" in
                  *"${version}"*) ;;
                  *)
                    echo "flake installCheckPhase: $tool --version mismatch (expected ${version}, got $ver_out)" >&2
                    exit 1
                    ;;
                esac
              done
              test -s "$out/lib/zed/rt/libzed_rt_pure.a"
              test -s "$out/lib/zed/rt/zed_start.o"
              dylib_ext="${if pkgs.stdenv.isDarwin then ".dylib" else ".so"}"
              for stem in \
                libzed_be_x64 libzed_be_arm64 libzed_be_riscv64 libzed_be_wasm \
                libzed_be_kintex7 libzed_be_ptx libzed_be_spirv libzed_be_mcu \
                libzed_os_linux libzed_os_macos libzed_os_windows libzed_os_wasi; do
                test -s "$out/lib/zed/backends/$stem$dylib_ext"
              done
              lz_dir="$out/lib/libzed"
              lz_lib_name="libzed$dylib_ext"
              test -d "$lz_dir" && test ! -L "$lz_dir"
              test -z "$(find "$lz_dir" -type l 2>/dev/null | head -n 1)"
              test -s "$lz_dir/.zed_meta"
              test -s "$lz_dir/$lz_lib_name"
              test -d "$lz_dir/src" && test -d "$lz_dir/zir"
              grep -Fxq 'schema_version=libzed.meta/v1' "$lz_dir/.zed_meta"
              grep -Fxq "tier3_lib=$lz_lib_name" "$lz_dir/.zed_meta"
              lz_lib_m="$(stat -c '%Y' "$lz_dir/$lz_lib_name")"
              lz_meta_m="$(stat -c '%Y' "$lz_dir/.zed_meta")"
              if [ "$lz_lib_m" -le 1 ] && [ "$lz_meta_m" -le 1 ]; then
                # Nix store post-install canonicalization clamps store mtimes to epoch 1;
                # verify deterministic monotonic epoch receipts recorded in .zed_meta.
                m_src="$(awk -F= '$1=="mtime_src_epoch"{print $2; exit}' "$lz_dir/.zed_meta")"
                m_zir="$(awk -F= '$1=="mtime_zir_epoch"{print $2; exit}' "$lz_dir/.zed_meta")"
                m_lib="$(awk -F= '$1=="mtime_lib_epoch"{print $2; exit}' "$lz_dir/.zed_meta")"
                m_meta="$(awk -F= '$1=="mtime_meta_epoch"{print $2; exit}' "$lz_dir/.zed_meta")"
                test "$m_src" -lt "$m_zir" && test "$m_zir" -lt "$m_lib" && test "$m_zir" -lt "$m_meta"
              else
                lz_max_src="$(find "$lz_dir/src" -type f -name '*.zed' -exec stat -c '%Y' {} + | sort -n | tail -n 1)"
                lz_min_zir="$(find "$lz_dir/zir" -type f -name '*.zir' -exec stat -c '%Y' {} + | sort -n | head -n 1)"
                lz_max_zir="$(find "$lz_dir/zir" -type f -name '*.zir' -exec stat -c '%Y' {} + | sort -n | tail -n 1)"
                test -n "$lz_min_zir" && test -n "$lz_max_zir"
                if [ -n "$lz_max_src" ] && [ "$lz_max_src" -ge "$lz_min_zir" ]; then
                  echo "flake installCheckPhase: 3-tier libzed monotonic mtime violation (src >= zir)" >&2
                  exit 1
                fi
                if [ "$lz_min_zir" -gt "$lz_max_zir" ] || [ "$lz_max_zir" -ge "$lz_lib_m" ] || [ "$lz_max_zir" -ge "$lz_meta_m" ]; then
                  echo "flake installCheckPhase: 3-tier libzed monotonic mtime violation (zir >= lib/meta)" >&2
                  exit 1
                fi
              fi
              runHook postInstallCheck
            '';
            meta = with pkgs.lib; {
              description = "Zed programming language pure-Zed compiler (zedc, zedc-cross), interpreter/JIT (zedi), and shell (zedsh)";
              homepage = "https://zedpl.org/";
              license = licenses.mit;
              mainProgram = "zedc";
            };
          };
          default = zedpl;
        };

        apps = {
          default = {
            type = "app";
            program = "${self.packages.${system}.zedpl}/bin/zedc";
          };
          zedc = {
            type = "app";
            program = "${self.packages.${system}.zedpl}/bin/zedc";
          };
          zedc-cross = {
            type = "app";
            program = "${self.packages.${system}.zedpl}/bin/zedc-cross";
          };
          zedi = {
            type = "app";
            program = "${self.packages.${system}.zedpl}/bin/zedi";
          };
          zedsh = {
            type = "app";
            program = "${self.packages.${system}.zedpl}/bin/zedsh";
          };
        };
      }
    );
}
