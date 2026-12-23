{
  description = "Zed programming language toolchain (zedc compiler, zedi interpreter/JIT, zedsh shell)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
      in
      {
        packages = rec {
          zedpl = pkgs.rustPlatform.buildRustPackage {
            pname = "zedpl";
            version = "0.0.1";
            src = ./.;
            cargoLock.lockFile = ./Cargo.lock;
            cargoBuildFlags = [ "-p" "zedc" "--bins" ];
            doCheck = false;
            nativeBuildInputs = pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.lld ];
            meta = with pkgs.lib; {
              description = "Zed programming language compiler (zedc), interpreter/JIT (zedi), and shell (zedsh)";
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
