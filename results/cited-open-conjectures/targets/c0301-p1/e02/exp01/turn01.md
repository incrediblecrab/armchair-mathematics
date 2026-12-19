```python
from pathlib import Path
from collections import Counter
from itertools import combinations
from fractions import Fraction
import re
import shutil
import subprocess

# Look for a task-local copy: the supplied excerpt ends during Lemma 5.2.
found_section = False
for folder in (Path("."), Path("papers"), Path("files"), Path("data")):
    if not folder.is_dir() or folder.is_symlink():
        continue
    for p in sorted(folder.iterdir()):
        if (p.is_symlink() or not p.is_file()
                or not re.search(r"2612[._-]01028|yao|eight.*conjectures|second.?paper|paper.?2",
                                 p.name, re.I)):
            continue
        if p.suffix.lower() in (".txt", ".tex", ".md"):
            text = p.read_text(errors="replace")
        elif p.suffix.lower() == ".pdf" and shutil.which("pdftotext"):
            text = subprocess.run(
                ["pdftotext", "-layout", str(p.resolve()), "-"],
                capture_output=True, check=True, timeout=30
            ).stdout.decode(errors="replace")
        else:
            continue
        text = text.replace("\f", "\n")
        start = re.search(r"(?im)^[ \t]*6[.\s]+Proof[^\n]*", text)
        if not start:
            continue
        sec = re.split(r"(?im)^[ \t]*7[.\s]+Proof", text[start.start():], maxsplit=1)[0]
        print("SOURCE:", p.name, start.group().strip())
        for line in sec.splitlines():
            if re.search(r"^\s*(Lemma|Theorem|Proposition|Corollary) 6\.|"
                         r"^\s*Proof of Conjecture|precisely \(1\.8\)|"
                         r"^.*(?:empty minor|some.*vanish|when k = 0).*$", line, re.I):
                print(line.strip()[:240])
        found_section = True
if not found_section:
    print("No local Section 6 proof text located; distinguish its announced scope from a proof inspection.")

def audit(kvec, positive):
    n = len(kvec) - 1
    d = 2*n - 2
    # Keys are (zero-based row, label). Boundary cells enter maxima only.
    cells = {(2*s, 0): kvec[0]*(s == 0) + kvec[n]*(s == n-1) for s in range(n)}
    cells.update({(2*s-1, -1): kvec[s] for s in range(1, n)})
    for (c, j), f in positive.items():
        assert 1 <= c <= d+1 and j > 0 and (c+j) % 2 == 1 and f > 0
        cells[c-1, j] = f

    # Every path meeting a nonzero cell stays below this cutoff.
    top = max(j for r, j in cells) + d
    dp = {j: cells.get((0, j), 0) for j in range(0, top+1, 2)}
    for r in range(1, d+1):
        dp = {j: cells.get((r, j), 0) + max(dp[h] for h in (j-1, j+1) if h in dp)
              for j in range(-(r % 2), top+1, 2)}
    path_max = max(dp.values())

    # Independent calculation: longest nested chain on the nonzero support.
    chains = {}
    for (r, j), f in sorted(cells.items()):
        if not f:
            continue
        a, b = (j-r-2)//2, (j+r-2)//2
        assert (b-a, a+b+2) == (r, j)
        chains[a,b] = f + max((w for (u,v), w in chains.items()
                               if a <= u <= v <= b), default=0)
    chain_max = max(chains.values(), default=0)
    weight = sum(j*f for (c,j), f in positive.items())
    assert path_max == chain_max
    return weight, path_max, chain_max, path_max <= sum(kvec)

kvec = (1, 0, 2, 1)
for f in ({(4,1): 2}, {(4,1): 2, (2,1): 1}):
    print("array", f, "(weight, path max, chain max, admissible):", audit(kvec, f))

n, k = len(kvec)-1, sum(kvec)
M = 2*(k+n)
lam = [sum(kvec[i:]) for i in range(1,n+1)]
h = [v+n-i+Fraction(1,2) for i,v in enumerate(lam, 1)]
pairs = [(int(h[i]-h[j]), int(h[i]+h[j])) for i,j in combinations(range(n), 2)]
assert pairs == [(lam[i]-lam[j]-i+j, lam[i]+lam[j]+2*n-i-j-1)
                 for i,j in combinations(range(n), 2)]  # zero-based i,j
residues = Counter(t for ab in pairs for e in ab for t in (e, M-e))
print("lambda, modulus, theta exponent pairs, residue multiplicities:",
      lam, M, pairs, sorted(residues.items()))

# At k=0 the numerator must cancel the entire denominator, residue by residue.
for n in range(1, 33):
    M = 2*n
    mult = Counter({0:n})
    for i,j in combinations(range(1,n+1), 2):
        for e in (j-i, 2*n-i-j+1):
            mult.update((e, M-e))
    assert all(mult[r] == n-1 + (r % 2 == 0) for r in range(M))
print("k=0: exact cancellation in every residue for ranks 1 through 32.")
```
