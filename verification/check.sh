#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
export TMPDIR="$PWD/.build" TMP="$PWD/.build" TEMP="$PWD/.build"
export XDG_CACHE_HOME="$PWD/.build/cache" OPENBLAS_NUM_THREADS=1
lean --version
python3 -B verification/check_scale.py
lake build WilsonNoise >.build/lake.log 2>&1 || { tail -50 .build/lake.log; exit 1; }
tail -1 .build/lake.log
lake env lean -j2 -s65536 -DwarningAsError=true --run verification/Replay.lean \
  JetBounds WilsonDensity WilsonNoise
