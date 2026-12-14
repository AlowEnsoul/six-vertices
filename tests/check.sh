#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for src in prufer enumerate; do
  g++ -std=c++17 -O3 -Wall -Wextra "$src.cpp" -o "$tmp/$src"
  "$tmp/$src" > "$tmp/$src.csv"
done
diff -u prufer.csv "$tmp/prufer.csv"
diff -u counts.csv "$tmp/enumerate.csv"
python3 - <<'PY'
import csv
def rows(name):
    with open(name) as f:
        return list(csv.DictReader(f))
def check(b):
    if not b:
        raise RuntimeError("Unexpected data")
u,l = rows("counts.csv"), rows("prufer.csv")
check([int(r["n"]) for r in u] == list(range(2,23)))
check([int(r["n"]) for r in l] == list(range(2,10)))
for row in u:
    n = int(row["n"])
    v = list(map(int,row["D_maximizers_by_k"].split()))
    check(len(v)==n//2 and v[0] >= 1)
    check(all(v[k-1] == (3 if (n,k)==(6,3) else 1) for k in range(2,len(v)+1)))
    check(row["violations"]=="0" and row["A_maximizers"]=="1")
for row in l:
    n = int(row["n"])
    check(int(row["labeled_trees"])==n**(n-2))
    check(row["failures"]=="0" and int(row["nonpath_k3_ties"])==(720 if n==6 else 0))
for a,x,y in [(u,"trees","D_comparisons"),(l,"labeled_trees","comparisons")]:
    print("PASS", x, sum(int(r[x]) for r in a), y, sum(int(r[y]) for r in a))
PY
