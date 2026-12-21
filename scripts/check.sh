#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p ../.lake/checks
out=$(mktemp -d ../.lake/checks/finite.XXXXXXXX)
export TMPDIR="$(cd "$out" && pwd)"
for name in binary_audit displacement_audit gcd_bounds uncertainty
do
    echo "Checking $name"
    python3 "$name.py" > "$out/$name.txt"
    diff -u "$name.txt" "$out/$name.txt"
done
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra constructions.cpp -o "$out/constructions"
"$out/constructions"
