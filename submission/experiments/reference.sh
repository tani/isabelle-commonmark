#!/bin/sh
# Build the pinned reference implementations of CommonMark 0.31.2 under build/reference:
#   build/reference/cmark/build/src/cmark        (C reference implementation, release 0.31.2)
#   build/reference/js/node_modules/commonmark   (JavaScript reference implementation 0.31.2)
set -eu
cd "$(dirname "$0")/../.."
out=build/reference
rev=eec0eeba6d31189fd828314576494566d539b1e3
mkdir -p "$out/cmark" "$out/js"
if [ ! -x "$out/cmark/build/src/cmark" ]; then
  curl -fsSL --retry 3 "https://codeload.github.com/commonmark/cmark/tar.gz/$rev" -o "$out/cmark.tar.gz"
  echo "8aa5b3f8f4ceea72ff11e9383f06097026e5201756c9297f90d41423b0c7fea6  $out/cmark.tar.gz" | sha256sum -c -
  tar xzf "$out/cmark.tar.gz" -C "$out/cmark" --strip-components=1
  cmake -S "$out/cmark" -B "$out/cmark/build" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF >/dev/null
  cmake --build "$out/cmark/build" -j >/dev/null
fi
cp submission/experiments/package.json submission/experiments/package-lock.json "$out/js/"
npm ci --prefix "$out/js" --ignore-scripts --no-audit --no-fund >/dev/null
"$out/cmark/build/src/cmark" --version | head -1
node -e 'console.log("commonmark.js", require("./build/reference/js/node_modules/commonmark/package.json").version)'
