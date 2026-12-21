#!/bin/sh
# Install the pinned component in the current Isabelle user environment.
set -eu
revision=ad39f8aa4017a6652cd3fb6bcfabacd89c62468d
dir=$("${ISABELLE:-isabelle}" getenv -b ISABELLE_HOME_USER)/isabelle-typst-$revision
mkdir -p "$dir"
cd "$dir"
curl -fsSL --retry 3 "https://codeload.github.com/tani/isabelle-typst/tar.gz/$revision" -o source.tar.gz
echo "40ddb20ebe1455c1b417ffee7d7a97375792c678389d20aa4449277b5336eccf  source.tar.gz" | sha256sum -c -
tar xzf source.tar.gz --strip-components=1
stage=$("${ISABELLE:-isabelle}" scala scripts/Stage.scala)
"${ISABELLE:-isabelle}" components -u "$stage"
