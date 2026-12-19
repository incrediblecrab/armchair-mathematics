```python
from pathlib import Path
from itertools import permutations, product
from collections import Counter
import os, re, shutil, subprocess
import sympy as sp

# Look for a primary text in the task directory only.
root = Path.cwd().resolve()
found = False
if root not in (Path(root.anchor), Path.home().resolve()):
    for base, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   d not in {"node_modules", "__pycache__", "site-packages", "venv"}]
        for name in names:
            p = Path(base, name)
            if p.is_symlink() or p.suffix.lower() not in {".pdf", ".tex", ".txt"}:
                continue
            if p.stat().st_size > 30_000_000:
                continue
            if p.suffix.lower() == ".pdf":
                if not shutil.which("pdftotext"):
                    print("PDF available but not extracted:", p.relative_to(root))
                    continue
                run = subprocess.run(["pdftotext", "-layout", str(p), "-"],
                                     capture_output=True, timeout=30)
                if run.returncode:
                    continue
                text = run.stdout.decode("utf-8", "replace")
            else:
                text = p.read_text(errors="replace")
            head = text[:6500].casefold()
            if "welker" not in head or "varchenko" not in head or "oriented matroid" not in head:
                continue
            found = True
            print("Possible primary text:", p.relative_to(root))
            lines = text.splitlines()
            hits = [i for i, line in enumerate(lines) if re.search(
                r"zero.set|zero coordinates|non.?zero exponent|weight of|proof of theorem 1|"
                r"theorem 1\.|\\begin\{theorem\}|block triangular", line, re.I)]
            for i in hits[:35]:
                print(" ".join(lines[max(0, i-1):i+5])[:850])
print("Task-local primary-text match:", found)

# Exact central determinant, with a negatively parallel pair and nonflat subsets.
# The three geometric lines are x=0, y=0, x+y=0. Their rays and all six
# open sectors have representatives on this integer grid.
sgn = lambda x: (x > 0) - (x < 0)
faces = {tuple(map(sgn, (x, -x, y, x+y)))
         for x, y in product(range(-3, 4), repeat=2)}
topes = sorted(F for F in faces if 0 not in F)
zeros = sorted({tuple(i+1 for i, s in enumerate(F) if not s) for F in faces})
w = sp.symbols("a b c d")
sep = [[tuple(int(x != y) for x, y in zip(P, Q)) for Q in topes] for P in topes]
coeff = Counter()
for perm in permutations(range(len(topes))):
    inv = sum(u > v for i, u in enumerate(perm) for v in perm[i+1:])
    powers = tuple(sum(sep[i][j][k] for i, j in enumerate(perm)) for k in range(4))
    coeff[powers] += (-1)**inv
det = sp.Poly.from_dict({k:v for k,v in coeff.items() if v}, w)
a,b,c,d = w
expected = (1-(a*b)**2)**2 * (1-c*c)**2 * (1-d*d)**2 * (1-(a*b*c*d)**2)
print("Topes:", len(topes), "covector zero sets (1-based):", zeros)
print("Leibniz determinant irreducible factorization:", sp.factor_list(det.as_expr()))
print("Exact residual after grouping the sign pairs:", (det - sp.Poly(expected, *w)).as_expr())
```
