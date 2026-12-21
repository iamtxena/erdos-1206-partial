#!/bin/sh
set -eu
cd "$(dirname "$0")"
CXX=${CXX:-g++}
$CXX -O3 -std=c++20 r62_sls.cpp -o /tmp/r62_sls_check
python3 - <<'PY'
import csv,subprocess
for fn,tk,jk,n in [("G_h.csv","t","J",206),("G_h_207_250_b63.csv","t_hi","J_lo",44)]:
    k=0
    for x in csv.DictReader(open(fn)):
        o=subprocess.run(["/tmp/r62_sls_check","check",x["h"],x["omission_hex"]],capture_output=True,text=True,check=True).stdout
        assert "ok" in o and f"t={x[tk]} J={x[jk]}" in o,(fn,x["h"],o); k+=1
    assert k==n; print(fn,k,"masks OK")
PY
python3 r62_cross.py
$CXX -O3 -std=c++17 -pthread b36_sidon.cpp -o /tmp/b36_sidon_check
for f in witnesses/*.txt.gz; do gzip -dc "$f" > /tmp/w.txt; /tmp/b36_sidon_check /tmp/w.txt "$(nproc)" 20000; done
rm -f /tmp/w.txt /tmp/r62_sls_check /tmp/b36_sidon_check
