{ pkgs, lib, ... }:

{
  packages = [
    pkgs.bacon pkgs.cargo-watch
    # dependencies of llvm at compile time
    pkgs.libffi pkgs.libxml2 pkgs.zlib
    # dependencies of lucu at runtime
    pkgs.lld_21
    pkgs.pkg-config
  ];

  languages.rust = {
    channel = "nightly";
    components = [
      "cargo"
      "rust-src"
      "rustc"
      "rustfmt"
      "clippy"
      "rust-analyzer"
    ];
    enable = true;
  };

  env.LLVM_SYS_211_PREFIX = "${pkgs.llvmPackages_21.libllvm.dev}";

  # lucu compile time bindings
  env.PKG_CONFIG_PATH = lib.makeSearchPathOutput "dev" "lib/pkgconfig" [
    pkgs.raylib
    (let version = "2026-12-06"; in pkgs.stdenv.mkDerivation {
      inherit version;
      pname = "hashmap.h";
      src = ./hashmap.h;
      dontUnpack = true;

      buildPhase = ''
        cp $src hashmap.h
        echo '#include "hashmap.h"' > hashmap.c

        $CC -c -fPIC hashmap.c -o hashmap.o
        $CC -shared hashmap.o -o libhashmap.so
        $AR rcs libhashmap.a hashmap.o
      '';

      installPhase = ''
        install -Dm644 hashmap.h  $out/include/hashmap.h
        install -Dm755 libhashmap.so $out/lib/libhashmap.so
        install -Dm644 libhashmap.a  $out/lib/libhashmap.a

        mkdir -p $out/lib/pkgconfig
        cat > $out/lib/pkgconfig/hashmap.pc <<EOF
        prefix=$out
        libdir=\''${prefix}/lib
        includedir=\''${prefix}/include

        Name: hashmap.h
        Description: single header hashmap implementation for C and C++
        Version: ${version}
        Libs: -L\''${libdir} -lhashmap
        Cflags: -I\''${includedir}
        EOF
      '';
    })
  ];

  # git-hooks.hooks = {
  #   # rustfmt.enable = true;
  #   # clippy.enable = true;
  #   tests = {
  #     enable = true;
  #     entry = "cargo test";
  #     files = "\\.(rs|lucu)$";
  #     pass_filenames = false;
  #   };
  # };
}
