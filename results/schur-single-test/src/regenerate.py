#!/usr/bin/env python3
"""Regenerate the five LRAT certificates from scratch. Not run by the gate, which needs only the committed certificates.

Pipeline per instance (suff10, suff11, suff12, ext10, ext11): src/encode.py writes the CNF; CaDiCaL 1.5.3 (python-sat
1.9.dev17, the pin in .github/requirements.txt) solves it and writes a DRAT proof; drat-trim (Marijn Heule and Nathan
Wetzler, MIT licence, fetched by refs/fetch.sh at a pinned commit and compiled here with $CC, default cc) checks the DRAT
proof and emits LRAT; src/lrat_check.py re-checks the LRAT. The SHA-256 of each CNF and LRAT is compared with the hashes
recorded in src/final_check.py. On December 19, 2026 two GitHub Actions runs of this pipeline gave identical hashes.

  sh refs/fetch.sh && python3 src/regenerate.py           compare only
  python3 src/regenerate.py --write                       also write src/lrat/<name>.lrat.gz
"""
import gzip
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDER = HERE.parent
sys.path.insert(0, str(HERE))
from encode import suff, ext, cnf_text  # noqa: E402
from lrat_check import lrat_check  # noqa: E402

RECORDED = {  # name: (CNF SHA-256, LRAT SHA-256), as printed on the runner; the gate holds the same table
    "suff10": ("da11b6635599e5c87d496ed120a1c68965333798c8bbdfe9f6a4ded9a34cf205", "b4e3568783156ce88a56bc584186bc39b4398ceef2623285272808f51679e495"),
    "suff11": ("49e5a69ef27802ea8585c18184260fbabae7383be48dce5c393db697799c9d8f", "13833d1c9385ef1bce24db63a880f79af5753fada34ca0bf54b6399d7e062bd8"),
    "suff12": ("285c9e78ec422252885902e7e49c18bf81b84ea7bb3f09b47e36d562e9276b40", "ea009a9b5dd00bd79ce4011372c1c1c0ed2aab48993a11d3780db782f6e7a613"),
    "ext10": ("4e431b684416946f1956e0b217de30ce33828d5bc5db88c52bc71efa598ffe23", "57a15c8b17e9600a07591424a13d8d22092e16f86e3869fab4112fb7fb865baa"),
    "ext11": ("aa3f5b54162ad6d70ad83869c173b35cb625328b0bd54c640ed91c3f1f6c2f84", "951988ae1641f5beaf505d62c7b98f0c41a6124aee4964a30c996e076e5ded34"),
}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def drat_trim():
    exe = FOLDER / "refs" / "drat-trim"
    src = FOLDER / "refs" / "drat-trim.c"
    if not exe.exists():
        if not src.exists():
            sys.exit("refs/drat-trim.c is missing: run sh refs/fetch.sh first")
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-o", str(exe), str(src)], check=True)
    return exe


def main():
    from pysat.solvers import Cadical153
    write = "--write" in sys.argv
    exe = drat_trim()
    good = True
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        for name, (cnf_hash, lrat_hash) in RECORDED.items():
            k = int(name[-2:])
            cl = suff(k) if name.startswith("suff") else ext(k)
            text = cnf_text(cl)
            (d / "f.cnf").write_text(text)
            s = Cadical153(bootstrap_with=cl, with_proof=True)
            sat = s.solve()
            proof = [] if sat else s.get_proof()
            s.delete()
            if sat:
                print(f"[{name}] solver says SAT: FAIL")
                good = False
                continue
            (d / "f.drat").write_text("".join(line.strip() + "\n" for line in proof))
            r = subprocess.run([str(exe), str(d / "f.cnf"), str(d / "f.drat"), "-L", str(d / "f.lrat"), "-t", "1300"],
                               capture_output=True, text=True)
            verified = any(line.strip() == "s VERIFIED" for line in r.stdout.splitlines())
            raw = (d / "f.lrat").read_bytes() if (d / "f.lrat").exists() else b""
            with open(d / "f.cnf") as f:
                ok, n, msg = lrat_check(f, raw.decode().splitlines())
            same = sha(text.encode()) == cnf_hash and sha(raw) == lrat_hash
            print(f"[{name}] CNF {sha(text.encode())[:12]}... drat-trim {'s VERIFIED' if verified else 'NOT VERIFIED'}; "
                  f"LRAT {sha(raw)[:12]}... {n} lemmas, {msg}; hashes {'equal to' if same else 'DIFFERENT from'} the recorded ones")
            good &= verified and ok
            if write and verified and ok:
                (HERE / "lrat" / f"{name}.lrat.gz").write_bytes(gzip.compress(raw, 9, mtime=0))
            for p in ("f.cnf", "f.drat", "f.lrat"):
                (d / p).unlink(missing_ok=True)
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
