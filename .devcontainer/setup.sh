#!/usr/bin/env bash
# Runs once, when the container is made.
set -euo pipefail
python -m pip install -e ".[dev]"
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake exe cache get
lake build
