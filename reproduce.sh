#!/bin/sh
# Run from an unpacked copy. Never overwrite a checked-in reference file.
set -eu
cd "$(dirname "$0")"
case "${1:-}" in
    ''|full) ;;
    *) echo 'Usage: sh reproduce.sh [full]' >&2; exit 2 ;;
esac
test "$#" -le 1 || exit 2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -BES - <<'PY'
import sys
if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10 or later is required")
PY
compare() {
    actual=$1
    ref=$2
    if ! cmp -s "$actual" "$ref"; then
        diff -u "$ref" "$actual" | head -80
        exit 1
    fi
    printf 'Verified %s\n' "$ref"
}
check_example() {
    python3 -BES "src/$1.py" >"$tmp/$1.log"
    compare "$tmp/$1.log" "output/${2:-$1}.log"
}
for check in certificate normalized transported adjoints autotopisms; do
    check_example "$check"
done
check_example test_family family
python3 -BES src/pair.py 3 1 4 1 --certificate >"$tmp/regenerated.log"
compare "$tmp/regenerated.log" output/regenerated.log
if [ "${1:-}" = full ]; then
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror src/exhaust.cpp -o "$tmp/exhaust"
    "$tmp/exhaust" >"$tmp/exhaust.log"
    compare "$tmp/exhaust.log" output/exhaust.log
    cat "$tmp/exhaust.log"
fi
echo 'Numerical checks passed. Lean is a separate check, described in README.md.'
