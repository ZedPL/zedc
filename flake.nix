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
        version = "0.9.0";
        releaseTag = "v${version}";
        bootstrapTag = "v0.9.0";
        targetId =
          if system == "x86_64-linux" then "x86_64-linux"
          else if system == "aarch64-linux" then "aarch64-linux"
          else if system == "x86_64-darwin" then "x86_64-macos"
          else if system == "aarch64-darwin" then "aarch64-macos"
          else throw "Unsupported Nix system: ${system}";
        bootstrapHashes = {
          x86_64-linux = "c6e2fe4a0c2be3b0300652653b7dd4cb5a8204857aef3591bbd20670b2797164";
          aarch64-linux = "6126c2371925511dcabc5aa10b7e30d248017a6a97815222ff7037327ede14de";
          x86_64-macos = "1d33270c222d18fc2340db6d6f6404ecfa3918b310fc1a54672ae37cfcce2e2e";
          aarch64-macos = "8f733aa7fa909dacd48fea2ca631bce135a4cca8805e644078a8f6f5359ba79e";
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
            nativeBuildInputs = [ pkgs.bash pkgs.clang pkgs.coreutils ]
              ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.lld ];
            dontConfigure = true;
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
                --fixpoint
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              stage_root="$PWD/dist/stage/zedpl-${releaseTag}-${targetId}"
              stage_bin="$PWD/dist/stage/zedpl-${releaseTag}-${targetId}/bin"
              mkdir -p "$out/bin" "$out/lib/zed" "$out/share/zed"
              cp "$stage_bin/zedc" "$out/bin/zedc"
              chmod +x "$out/bin/zedc"
              if [ -L "$stage_bin/zedc-cross" ]; then
                cp -P "$stage_bin/zedc-cross" "$out/bin/zedc-cross"
              elif [ -f "$stage_bin/zedc-cross" ]; then
                cp "$stage_bin/zedc-cross" "$out/bin/zedc-cross"
                chmod +x "$out/bin/zedc-cross"
              fi
              for tool in zedi zedsh; do
                if [ -L "$stage_bin/$tool" ]; then
                  cp -P "$stage_bin/$tool" "$out/bin/$tool"
                elif [ -f "$stage_bin/$tool" ]; then
                  cp "$stage_bin/$tool" "$out/bin/$tool"
                  chmod +x "$out/bin/$tool"
                else
                  ln -s zedc "$out/bin/$tool"
                fi
              done
              cp "$stage_root/lib/zed/rt_shim.o" "$out/lib/zed/rt_shim.o"
              chmod 0644 "$out/lib/zed/rt_shim.o"
              cp "$stage_root/share/zed/rt_shim.c" "$out/share/zed/rt_shim.c"
              chmod 0644 "$out/share/zed/rt_shim.c"
              if [ -d "$stage_root/lib/zed/backends" ]; then
                mkdir -p "$out/lib/zed/backends"
                for be in "$stage_root/lib/zed/backends"/libzed_*; do
                  if [ -L "$be" ]; then
                    cp -P "$be" "$out/lib/zed/backends/$(basename "$be")"
                  elif [ -f "$be" ]; then
                    cp "$be" "$out/lib/zed/backends/$(basename "$be")"
                    chmod 0755 "$out/lib/zed/backends/$(basename "$be")"
                  fi
                done
              fi
              runHook postInstall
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
