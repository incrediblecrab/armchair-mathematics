```python
from itertools import product
from collections import Counter
import ctypes.util, importlib.util, shutil, time
import numpy as np

print("exact solver availability:", {
    k: importlib.util.find_spec(k) is not None
    for k in ("z3", "cvc5", "pysmt", "pysat", "ppl", "gmpy2")
}, "libz3:", ctypes.util.find_library("z3"), "z3 executable:", shutil.which("z3"), flush=True)

start = time.monotonic()
alphabet = [(s*x, s*y, s, s) for s in (1, -1)
            for x in (0, 1, 2, 5) for y in (0, 1, 2, 5)]
digits = "0123456789ABCDEFGHIJKLMNOPQRSTUV"

def minimal(rows, width):
    a = np.array(sorted(set(rows)), dtype=np.int64).reshape(-1, width)
    if len(a) < 2:
        return a
    # a contains no duplicates, so exactly one dominator means minimal.
    keep = []
    for j in range(0, len(a), 64):
        b = a[j:j+64]
        keep.extend(((a[:, None, :] <= b).all(axis=2).sum(axis=0) == 1).tolist())
    return a[keep]

def rowstep(d, q, v, own):
    z = v * (1 - 4*own)
    h = max(0, -v if own else v)
    return d + z, min(q + z, d + z - 4*h)

def poolstep(front, col):
    v, w, s, _ = col
    out = []
    for d, q, e, p, l, h in front.tolist():
        for k in range(3):
            f, u = rowstep(d, q, v, k == 0)
            g, z = rowstep(e, p, w, k == 1)
            if u > 0 or z > 0:
                continue
            lo, hi = l+s, h+s
            if k == 2:
                if s > 0:
                    hi -= 4
                else:
                    lo += 4
                lo, hi = sorted((lo, hi))
            if hi <= 4:
                out.append((f, u, g, z, lo, hi))
    return minimal(out, 6)

# Reconstruct reference words, rather than treating an abstract frontier as an instance.
fronts = [np.zeros((1, 6), dtype=np.int64)]
words = [()]
mins = [fronts[0][0]]
pos = 0
while pos < len(words):
    w = words[pos]
    for j, col in enumerate(alphabet):
        a = poolstep(fronts[pos], col)
        assert len(a), ("empty ordinary frontier", w, j)
        low = a.min(axis=0)
        if not any((low <= m).all() and
                   (a[:, None, :] <= b).all(axis=2).any(axis=0).all()
                   for m, b in zip(mins, fronts)):
            words.append(w + (j,))
            fronts.append(a)
            mins.append(low)
    pos += 1
    if len(words) > 800 or time.monotonic() - start > 155:
        break
print("ordinary references:", len(words), "expanded:", pos,
      "depths:", sorted(Counter(map(len, words)).items()), flush=True)

def labeled_step(front, col):
    out = []
    for state in front.tolist():
        for k in range(4):
            a = tuple(y for i, v in enumerate(col)
                      for y in rowstep(*state[2*i:2*i+2], v, k == i))
            if max(a[1::2]) <= 0:
                out.append(a)
    return minimal(out, 8)

def comps(t):
    return [(a, b, c, t-a-b-c) for a in range(t+1)
            for b in range(t+1-a) for c in range(t+1-a-b)]

# Uniformity over four shared-sign suffix columns is an exact prefilter.
# If G goods arrive, row i has harmful coefficient B_i=G-owned_goods+3*owned_chores.
# Uniform fairness from (D,R) is equivalent to B_i<=4 and D<=(4-B_i)*R.
need = {}
for G in range(5):
    need[G] = np.array(sorted({
        tuple(G-g[i]+3*c[i] for i in range(4))
        for g in comps(G) for c in comps(4-G)
        if all(G-g[i]+3*c[i] <= 4 for i in range(4))
    }), dtype=np.int64).reshape(-1, 4)

lab = {(): np.zeros((1, 8), dtype=np.int64)}
hard = {}
for w in words:
    if w:
        lab[w] = labeled_step(lab[w[:-1]], alphabet[w[-1]])
    d, q = lab[w][:, ::2], lab[w][:, 1::2]
    assert ((d-q) % 4 == 0).all()
    r = (d-q)//4
    cap = np.where(r == 0, 4, np.minimum(4, (-q)//np.maximum(1, r)))
    bad = [G for G, a in need.items() if not
           (a[None, :, :] <= cap[:, None, :]).all(axis=2).any()]
    if bad:
        hard[w] = bad
    if time.monotonic() - start > 253:
        break

from math import comb
print("labeled references:", len(lab), "minimal states:", sum(map(len, lab.values())))
print("four-column residuals by number of goods:",
      {G: comb(4, G)*sum(G in gs for gs in hard.values()) for G in range(5)})
print("reference words grouped by residual G (alphabet IDs in base 32; '_' is empty):")
for gs in sorted(set(map(tuple, hard.values()))):
    print(gs, " ".join("".join(digits[j] for j in w) or "_"
                       for w in hard if tuple(hard[w]) == gs))
print("elapsed:", round(time.monotonic()-start, 2))
```
