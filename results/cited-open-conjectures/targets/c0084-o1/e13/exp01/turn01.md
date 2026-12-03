```python
from pathlib import Path
from collections import Counter
import hashlib

# Look for the prior mask-automaton implementation in the task directory.
print("cwd entries:", sorted(p.name for p in Path(".").iterdir())[:100])
print("possible replay files:", sorted(
    str(p) for p in Path(".").glob("*/*")
    if p.is_file() and p.suffix in {".py", ".npz", ".pkl", ".json", ".gz"}
)[:100])

# Independent finite-length oracle for A(w,x) and B(w,x).
# h[j] is the height of g(alpha_j). The regular dominant height functional
# has trivial stabilizer, so these integer triples distinguish group elements.
C = ((2,-1,-4), (-1,2,-2), (-2,-1,2))
def step(h, s):
    return tuple(h[j] - C[s][j]*h[s] for j in range(3))

L = 14
H = [(1,1,1)]
idx = {H[0]: 0}
word = [()]
length = [0]
for g,h in enumerate(H):
    if length[g] == L:
        break
    for s in range(3):
        if h[s] > 0:
            k = step(h,s)
            if k not in idx:
                idx[k] = len(H)
                H.append(k)
                word.append(word[g]+(s,))
                length.append(length[g]+1)
R = [tuple(idx.get(step(h,s),-1) for s in range(3)) for h in H]
def evaluate(u):
    v = 0
    for s in u:
        v = R[v][s]
        assert v >= 0
    return v

down, covers = [], []
for g,u in enumerate(word):
    # Strong exchange: delete in a reduced word, but do NOT require that
    # the remaining expression be reduced when counting reflection edges.
    ds = tuple(evaluate(u[:i]+u[i+1:]) for i in range(len(u)))
    assert len(set(ds)) == len(u) and all(length[v] < len(u) for v in ds)
    down.append(ds)
    covers.append(tuple(v for v in ds if length[v]+1 == len(u)))

def letters(g):
    return "".join("abc"[s] for s in word[g]) or "e"

digest = hashlib.sha256()
total = Counter()
for n in range(6,L+1):
    stats = Counter()
    for w in (i for i in range(len(H)) if length[i] == n):
        layers = [{w}]
        for _ in range(6):
            layers.append({v for y in layers[-1] for v in covers[y]})
        ups = Counter(v for layer in layers[:6] for y in layer
                      for v in down[y] if length[v] >= n-6)
        pos4 = {z for z in layers[4] if ups[z] > 4}
        pos5 = {y for y in layers[5] if ups[y] > 5}
        under4 = {x for z in pos4 for y in covers[z] for x in covers[y]}
        under5 = {x for y in pos5 for x in covers[y]}
        regular = {x for x in layers[6] if ups[x] == 6}
        assert all(ups[x] >= 6 for x in layers[6])
        A = regular & under4
        B = regular & under5
        diff = A-B
        stats.update(tops=1, pairs=len(layers[6]), regular=len(regular),
                     A=len(A), B_regular=len(B), A_minus_B=len(diff))
        for x in sorted(regular):
            digest.update(f"{w},{x},{int(x in A)},{int(x in B)};".encode())
        if diff:
            x = min(diff)
            z = min(z for z in pos4
                    if any(x in covers[y] for y in covers[z]))
            print("SHORTEST BOUNDED HIT", letters(w), letters(x), letters(z),
                  "q(z)", ups[z]-4, flush=True)
            print("upward neighbors (word,degree):",
                  [(letters(y), length[y]+ups[y])
                   for layer in layers[:6] for y in sorted(layer)
                   if x in down[y]])
            raise SystemExit
    total.update(stats)
    print(n, dict(stats), flush=True)
print("totals", dict(total), "pair-label sha256", digest.hexdigest())
```
