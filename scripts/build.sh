#!/usr/bin/env bash
# Build the proofs, replay the terms vectors, print the headline axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake exe pull-fixtures
lake env lean scripts/Axioms.lean
