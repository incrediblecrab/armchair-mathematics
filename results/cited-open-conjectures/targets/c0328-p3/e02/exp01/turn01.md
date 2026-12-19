```python
from pathlib import Path

# Look for a local copy of [12] in the task inputs, without using the network.
root = Path.cwd().resolve()
sources = []
if root not in (Path(root.anchor), Path.home().resolve()):
    for folder in ("", "papers", "references", "inputs", "data"):
        directory = root / folder
        if directory.is_dir() and not directory.is_symlink():
            for p in directory.iterdir():
                if p.is_file() and not p.is_symlink() and p.suffix.lower() in (
                    ".pdf", ".tex", ".txt", ".bib", ".html"
                ):
                    sources.append(str(p.relative_to(root)))
print("Local source candidates:", sorted(sources))

def H(r, s, m):
    # (1-q)G(r,s) = prod_{i=1}^r (1-q^(s+i)) / prod_{i=2}^r (1-q^i).
    h = [1] + [0] * m
    for i in range(2, r + 1):
        for k in range(i, m + 1):
            h[k] += h[k-i]
    for j in range(s + 1, s + r + 1):
        for k in range(m, j - 1, -1):
            h[k] -= h[k-j]
    return h

# These are Pak-Panova Theorem 6 exceptions, not assumed to be exclusions in [12].
exceptions = [(5,6), (5,10), (5,14), (6,6), (6,7),
              (6,9), (6,11), (6,13), (7,10)]
for a in (2, 3):
    checked = negative = ties = 0
    for b, c in exceptions:
        d, rem = divmod(b*c, a)
        if rem:
            continue
        m = b*c // 2
        large, small = H(b,c,m), H(a,d,m)
        delta = [x-y for x,y in zip(large, small)]
        checked += m
        negative += sum(x < 0 for x in delta[1:])
        ties += delta[1:].count(0)
        print((a,b,c,d), "delta[1..%d] =" % m, delta[1:])
        for k in range(1, m + 1):
            if delta[k] < 0:
                print("REVERSAL: k, H(b,c;k), H(a,d;k) =", k, large[k], small[k])
    print("a, comparisons, negative, ties:", a, checked, negative, ties)
```
