{
  description = "Zed programming language pure-Zed self-hosted toolchain (zedc compiler, zedi interpreter/JIT, zedsh shell)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
        targetId =
          if system == "x86_64-linux" then "x86_64-linux"
          else if system == "aarch64-linux" then "aarch64-linux"
          else if system == "x86_64-darwin" then "x86_64-macos"
          else if system == "aarch64-darwin" then "aarch64-macos"
          else throw "Unsupported Nix system: ${system}";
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
            version = "0.9.1";
            src = ./.;
            nativeBuildInputs = [ pkgs.bash pkgs.clang pkgs.coreutils ]
              ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.lld ];
            dontConfigure = true;
            buildPhase = ''
              runHook preBuild
              if [ -z "''${ZED_BOOTSTRAP_BIN:-}" ]; then
                echo "Set ZED_BOOTSTRAP_BIN=/path/to/zedc (e.g. v0.9.0 release binary) to build offline in Nix." >&2
                exit 1
              fi
              bash scripts/build_pure_zed_release.sh build-native \
                --target "${targetId}" \
                --tag "v0.9.1" \
                --bootstrap-bin "$ZED_BOOTSTRAP_BIN" \
                --out-dir "$PWD/dist/out" \
                --fixpoint
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p "$out/bin"
              cp "$PWD/dist/out/zedc" "$out/bin/zedc"
              chmod +x "$out/bin/zedc"
              ln -s zedc "$out/bin/zedi"
              ln -s zedc "$out/bin/zedsh"
              runHook postInstall
            '';
            meta = with pkgs.lib; {
              description = "Zed programming language pure-Zed compiler (zedc), interpreter/JIT (zedi), and shell (zedsh)";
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
