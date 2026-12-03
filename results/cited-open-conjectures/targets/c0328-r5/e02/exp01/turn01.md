```python
from pathlib import Path
from collections import defaultdict
import re
import shutil
import subprocess

# Look for the primary source locally, not another paper merely citing [12].
roots = [Path("."), Path("papers"), Path("references"), Path("sources")]
primary = False
for root in roots:
    if not root.is_dir():
        continue
    for p in sorted(root.iterdir()):
        if not p.is_file() or p.suffix.lower() not in {".pdf", ".tex", ".txt"}:
            continue
        named = re.search(r"zanello|bergeron|p2[._-]?17", p.name, re.I)
        if p.suffix.lower() == ".pdf":
            tool = shutil.which("pdftotext")
            if not tool:
                if named:
                    print("Possible primary PDF, no text extractor:", p)
                continue
            def extract(args):
                return subprocess.run([tool, *args, str(p), "-"], capture_output=True,
                                      text=True, errors="replace", timeout=30)
            head = extract(["-f", "1", "-l", "1"])
            if head.returncode or not re.search(r"on\s+bergeron.{0,8}\s+positivity", head.stdout[:1500], re.I):
                continue
            result = extract(["-layout"])
            result.check_returncode()
            text = result.stdout
        else:
            text = p.read_text(errors="replace")
            if not re.search(r"on\s+bergeron.{0,12}\s+positivity", text[:3500], re.I):
                continue
        primary = True
        print("Primary-source candidate:", p)
        for m in list(re.finditer(r"(?im)^\s*(?:theorem\s+\d+|\\begin\{theorem\})", text))[:8]:
            print(" ".join(text[m.start():m.start()+700].split()))
if not primary:
    print("No identifiable local copy of Zanello's theorem; the citation alone does not verify its scope.")

# G(r,s) = G(r-1,s) + q^r G(r,s-1), with G(0,s)=G(r,0)=1.
# Independently compute the subtrahend through rank h from the factorial quotient.
def product_half(a, d, h):
    v = [1] + [0]*h
    for i in range(1, a+1):
        for k in range(h, d+i-1, -1):
            v[k] -= v[k-d-i]
        for k in range(i, h+1):
            v[k] += v[k-i]
    return v

limit = 60
row = [[1] for _ in range(limit+1)]
stats = defaultdict(lambda: [0, 0, 0, 0])  # rectangles, slopes, negative, zero at k>a
first_bad = None
for c in range(1, limit+1):
    for b in range(1, limit+1):
        left = row[b-1]
        g = [0]*b + row[b]
        g[:len(left)] = [x+y for x, y in zip(g, left)]
        row[b] = g
        if b > c:
            continue
        for a in (2, 3):
            n = b*c
            if b <= a or n % a:
                continue
            d, h = n//a, n//2
            small = product_half(a, d, h)
            D = [x-y for x, y in zip(g, small)]
            branch = ("square" if b == c else "both divisible" if b%a == c%a == 0
                      else "only b divisible" if b%a == 0 else "only c divisible")
            t = stats[a, branch]
            t[0] += 1
            t[1] += h
            for k in range(1, h+1):
                slope = D[k]-D[k-1]
                if slope < 0:
                    t[2] += 1
                    if first_bad is None:
                        first_bad = (a,b,c,d,k,D[k-1],D[k])
                t[3] += (slope == 0 and k > a)
            if b == c == 2*a:
                print("Smallest nontrivial square:", (a,b,c,d), "D[0:midpoint+1] =", D)
print("a, divisibility branch: rectangles, first-half slopes, negative slopes, plateaus at k>a")
for key, counts in sorted(stats.items()):
    print(key, *counts)
print("First counterexample (a,b,c,d,k,D[k-1],D[k]):", first_bad)
```
