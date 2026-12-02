```python
from itertools import product, combinations_with_replacement
from functools import lru_cache

# Bits: 1 = black. A weight bit at position k means k black lobe vertices.
bits = (0, 1)
lengths = tuple(range(5, 22, 2))

def good(c, u, v, w):
    return (u == c) + (v == c) + (w == c) <= 1

@lru_cache(None)
def transitions(state, kind, ext):
    # Before column i: past endpoints b[i-2],x[i-2],b[i-1],x[i-1];
    # future endpoints z[i],y[i],z[i+1],y[i+1]; optionally z[i-1].
    u, v, p, q, z, y, t, h = state[:8]
    partner = ext if kind == 0 else t if kind == 1 else state[8]
    out = []
    for x, Z, Y in product(bits, repeat=3):  # Z,Y are at i+2
        a = int(x + y + z <= 1)             # opposite the unique majority
        b = int(x + h + Z <= 1)
        if good(x, a, b, Y) and good(y, a, p, v) and good(z, a, u, partner):
            dest = (p, q, b, x, t, h, Z, Y) + ((z,) if kind == 1 else ())
            out.append((dest, a + b + x + y + z))
    return out

masks = {(n, e): 0 for n in lengths for e in bits}
for ext in bits:
    for start in product(bits, repeat=8):
        if start[4] != 1:                   # pin z0 black; complement later
            continue
        dp = {start: 1}
        for i in range(max(lengths)):
            kind = 0 if i == 0 else 1 if i % 2 else 2
            nxt = {}
            for state, mask in dp.items():
                for dest, shift in transitions(state, kind, ext if i == 0 else -1):
                    nxt[dest] = nxt.get(dest, 0) | (mask << shift)
            dp = nxt
            if i + 1 in lengths:
                masks[i + 1, ext] |= dp.get(start, 0)  # close the cyclic seam

tables = {}
for (n, e), mask in masks.items():
    ds = {2*k - 5*n for k in range(5*n + 1) if (mask >> k) & 1}
    tables[n, 1, e] = ds
    tables[n, 0, 1-e] = {-d for d in ds}

def compact(ds):
    t = sorted(ds)
    if t and t == list(range(t[0], t[-1]+1, 2)):
        return (t[0], t[-1], 2)
    return t

for n in lengths:
    print("lobe n, D(z0=B,ext=W), D(z0=B,ext=B):",
          n, compact(tables[n, 1, 0]), compact(tables[n, 1, 1]))

core_cases = []
for c in product(bits, repeat=5):
    u, v, *qs = c
    if not good(u, *qs) or not good(v, *qs):
        continue
    for zs in product(bits, repeat=3):
        if all(good(q, u, v, z) for q, z in zip(qs, zs)):
            core_cases.append((2*sum(c)-5, tuple(zip(zs, qs))))

def spectrum(ns):
    total = set()
    for core_d, pins in core_cases:
        ds = {core_d}
        for n, (z, q) in zip(ns, pins):
            ds = {a+b for a in ds for b in tables[n, z, q]}
        total.update(ds)
    return total

triples = list(combinations_with_replacement(lengths, 3))
failures, planted_missing, gaps = [], [], []
for ns in triples:
    ds = spectrum(ns)
    planted = 1 + sum(ns)
    if not {-2, 0, 2} <= ds:
        failures.append((ns, sorted({-2, 0, 2} - ds)))
    if not {-planted, planted} <= ds:
        planted_missing.append(ns)
    if ds != set(range(-planted, planted+1, 2)):
        gaps.append(ns)
print("triples:", len(triples), "missing targets:", failures,
      "missing planted extrema:", planted_missing, "non-full spectra:", gaps)
print("example (5,5,5) full D spectrum:", sorted(spectrum((5,5,5))))
```
