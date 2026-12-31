#!/bin/bash
# Compile the given modules in order without rescanning Mathlib, e.g. ./check.sh GD Rate
cd "$(dirname "$0")" || exit 1
B=.lake/build/lib/lean; mkdir -p $B/LeanCertificates
P=$B; for d in .lake/packages/*/.lake/build/lib/lean; do P=$P:$PWD/$d; done
for m in "$@"; do
  LEAN_PATH=$P lean -o $B/LeanCertificates/$m.olean LeanCertificates/$m.lean || exit 1
  echo "ok $m"
done
