```python
from pathlib import Path
from shutil import which
from subprocess import run
from collections import defaultdict
import re

# Look for the primary source in the working directory and its reference folders.
root = Path.cwd()
dirs = [root] + [root / s for s in ("papers", "references", "refs", "sources", "data", "files")]
found = False
for folder in dirs:
    if not folder.is_dir():
        continue
    for f in sorted(folder.iterdir()):
        if not f.is_file() or f.suffix.lower() not in {".pdf", ".tex", ".txt"}:
            continue
        if f.suffix.lower() == ".pdf":
            if not which("pdftotext"):
                print("PDF requiring a reader:", f.name)
                continue
            def read_pdf(first_page):
                pages = ["-f", "1", "-l", "1"] if first_page else []
                p = run(["pdftotext", "-layout", *pages, str(f), "-"],
                        capture_output=True, timeout=30)
                return p.stdout.decode(errors="replace") if p.returncode == 0 else ""
            head = read_pdf(True)
        else:
            with f.open(errors="replace") as stream:
                head = stream.read(8000)
        title = re.sub(r"[^a-z]+", " ", head.lower())
        if not ("zanello" in title and "positivity problem" in title and "bergeron" in title):
            continue
        if "schur positivity of lucas" in title:
            continue
        found = True
        print("Possible primary source:", f.relative_to(root))
        text = read_pdf(False) if f.suffix.lower() == ".pdf" else f.read_text(errors="replace")
        for m in re.finditer(r"(?im)^\s*(?:(?:theorem|corollary|conjecture)\s+\d+"
                             r"|\\begin\{(?:theorem|thm|corollary|cor|conjecture)\})", text):
            print(" ".join(text[m.start():m.end()+350].split()))
if not found:
    print("No identifiable local copy of [12] in the checked locations.")

# For prime p=2,3, at least one of b,c is px. Transposition therefore
# puts the difference in the form G(px,y)-G(p,xy), including when px>y.
def slopes(r, s, K):
    v = [1] + [0]*K
    for i in range(2, r+1):
        for k in range(i, K+1):
            v[k] += v[k-i]
    for i in range(1, r+1):
        for k in range(K, s+i-1, -1):
            v[k] -= v[k-s-i]
    return v

stats = defaultdict(lambda: [0, 0, None, None])
for p in (2, 3):
    for b in range(p, 19):
        for c in range(b, 19):
            N = b*c
            if N % p:
                continue
            d, K = N//p, N//2
            x, y = (b//p, c) if b % p == 0 else (c//p, b)
            assert x*y == d and sorted((p*x, y)) == [b, c]
            big = slopes(b, c, K)
            assert big == slopes(p*x, y, K)
            small = slopes(p, d, K)
            S = [big[k]-small[k] for k in range(1, K+1)]
            if b == p:
                assert not any(S)
                continue
            key = (p, b % p == 0, c % p == 0, N % 2)
            v = stats[key]
            v[0] += 1
            v[1] += K
            v[2] = min(S) if v[2] is None else min(v[2], min(S))
            v[3] = S[-1] if v[3] is None else min(v[3], S[-1])
            if min(S) < 0:
                k = S.index(min(S))+1
                print("COUNTEREXAMPLE (a,b,c,d;k), slopes, S:",
                      (p,b,c,d,k), big[k], small[k], S[k-1])
print("(a, a divides b, a divides c, area parity): rectangles, ranks, min S, min center S")
for key, value in sorted(stats.items()):
    print(key, *value)
```
