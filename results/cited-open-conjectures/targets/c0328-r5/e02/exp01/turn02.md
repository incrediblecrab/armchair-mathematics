```python
from pathlib import Path
from functools import cache
from shutil import which
import re
import subprocess

# Check nested task documents as well as the top-level files checked in turn 1.
found = []
title = re.compile(r"on\s+bergeron.{0,12}?\s+positivity\s+problem", re.I | re.S)
for root, dirs, files in Path(".").walk():
    dirs[:] = [d for d in dirs if not d.startswith(".") and d not in
               {"node_modules", "__pycache__", "venv"} and not (root/d).is_symlink()]
    for name in files:
        p = root/name
        if p.is_symlink() or not p.is_file():
            continue
        ext = p.suffix.lower()
        if ext == ".pdf" and which("pdftotext"):
            def pdftext(args):
                return subprocess.run(["pdftotext", *args, str(p), "-"], capture_output=True,
                                      text=True, errors="replace", timeout=30)
            head = pdftext(["-f", "1", "-l", "1"])
            if head.returncode or not title.search(head.stdout[:2000]):
                continue
            full = pdftext(["-layout"])
            full.check_returncode()
            text = full.stdout
        elif ext in {".tex", ".txt", ".md", ".html", ".xml"}:
            with p.open(errors="replace") as f:
                head = f.read(6000)
                if not title.search(head):
                    continue
                text = head + f.read()
        else:
            continue
        found.append(str(p))
        for hit in list(re.finditer(r"(?im)^\s*(?:theorem\s+\d+|\\begin\{(?:theorem|thm)\})", text))[:8]:
            print(str(p), " ".join(text[hit.start():hit.start()+1100].split()))
print("Local primary-source candidates:", found)

# Test an all-parameter coverage certificate using (23).
# Orient the rectangle as r=am, s=the other side, so d=ms.
@cache
def G(r, s):
    if min(r, s) == 0:
        return (1,)
    p = [0]*r + list(G(r, s-1))
    for k, v in enumerate(G(r-1, s)):
        p[k] += v
    return tuple(p)

def koh(parts, s, N, offset=0):
    # Shifted KOH summand, padded in ambient degree N.
    shift = offset + sum(x*(x-1) for x in parts)
    f = [1]
    weight = 0
    for j, x in enumerate(parts, 1):
        weight += x
        drop = x - (parts[j] if j < len(parts) else 0)
        if not drop:
            continue
        width = j*(s+2)-2*weight
        assert width >= 0
        g = G(drop, width)
        v = [0]*(len(f)+len(g)-1)
        for k, u in enumerate(f):
            for h, w in enumerate(g):
                v[k+h] += u*w
        f = v
    assert 2*shift + len(f)-1 == N
    return [0]*shift + f + [0]*shift

def addto(x, y):
    for k, v in enumerate(y):
        x[k] += v

for a in (2, 3):
    rectangles = groups = ranks = 0
    for m in range(2, 9):
        for s in range(a+1, 19):
            r, d, N = a*m, m*s, a*m*s
            # The rectangular partition (a^m) of r gives the terminal small Gaussian.
            terminal = koh([a]*m, s, N)
            offset = a*(a-1)*m
            assert terminal == [0]*offset + list(G(a, d-2*(a-1)*m)) + [0]*offset
            small_sum = terminal.copy()
            seen = set()

            def compare_group(partitions, small_parts, i):
                global groups, ranks
                target = koh(small_parts, d-2*(a-1)*i, N, a*(a-1)*i)
                addto(small_sum, target)
                diff = [-v for v in target]
                for parts in partitions:
                    key = tuple(parts)
                    assert key not in seen and key != (a,)*m and sum(key) == r
                    seen.add(key)
                    addto(diff, koh(parts, s, N))
                assert diff == diff[::-1] and diff[0] >= 0
                for k in range(1, N//2+1):
                    assert diff[k] >= diff[k-1], (a,m,s,i,small_parts,k,diff[k-1:k+1])
                groups += 1
                ranks += N//2

            for i in range(m):
                compare_group([[a]*i + [1]*(r-a*i)], [1]*a, i)
                if a == 3:
                    compare_group(([3]*i + [2]*j + [1]*(3*(m-i)-2*j)
                                   for j in range(1, m-i+1)), [2,1], i)
            assert small_sum == list(G(a, d))
            rectangles += 1
    print(f"a={a}: oriented rectangles={rectangles}, distinct group comparisons={groups}, "
          f"first-half inequalities={ranks}; all pass, residuals cancel exactly.")

# Symbolic endpoint checks for the only nonsingleton comparison:
# small (2,1) needs unit rises from 6i+2 through d+2i.
# big (3^i,2^j,1^ell) guarantees unit rises from L through R.
import sympy as sp
i,j,m,s = sp.symbols("i j m s", integer=True)
ell = 3*(m-i)-2*j
A = i*(s-4)
B = (i+j)*(s+2)-2*(3*i+2*j)
C = (i+j+ell)*(s+2)-6*m
L = 6*i+2*j
R = sp.expand(L+B)
assert sp.expand(B-(A+j*(s-2))) == sp.expand(C-B-ell*s) == 0
assert sp.expand(2*L+A+B+C-3*m*s) == 0
assert L.subs(j,1) == 6*i+2 and sp.expand(R.subs(j,m-i)-m*s-2*i) == 0
u,v = sp.symbols("u v", nonnegative=True)
print("Guaranteed intervals [L,R]:", L, R)
print("Gap certificate R(j)+1-L(j+1), at s=4+u, j=1+v:",
      sp.expand((R+1-L.subs(j,j+1)).subs({s:4+u,j:1+v})))
```
