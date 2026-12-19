```python
import base64, itertools as it, json, zlib
from collections import Counter
from pathlib import Path
import numpy as np

backup = 'c-n2yK@P(p3`EfjdBI@gkh37}e~r>sP159x1=5oltQlj-!nB#ziD}Ad7h9JI6R?(PUhhbg?l9>I7&~CAkeP&zxC2I~kEoC=H!R=g9<QH?jt$c~>Qu0(V2X6a?Zjs7y|(frztFbQPR%%GlT@7&;$P<rSUHCx'
data = json.loads(zlib.decompress(base64.b85decode(backup)))
E = [1, 4, 16]
v = np.arange(64)
pw = np.array([1, 4, 16])
C = (v[:, None] // pw) % 4
add = ((C[:, None] + C[None, :]) % 4) @ pw

# Average an arbitrary feasible quadratic over the independent cyclic
# permutations of the six triples. The group has odd order, and all
# indexed zero-sum rows are permuted, so every RHS remains 1.
# Its invariant monomials are the 11 parity sums, their 55 pairwise
# products, and the 6 within-triple pair sums binom(m_i,2) mod 2.
quad = []
for w in range(1 << 11):
    r = 1 | (w << 1)  # bit 0 is the RHS
    b = 12
    for j in range(1, 11):
        if (w >> j) & 1:
            r |= (w & ((1 << j) - 1)) << b
        b += j
    assert b == 67
    quad.append(r)

m = np.array(list(it.product(*([range(4)] * 6 + [range(2)] * 3))), dtype=int)
length = m.sum(axis=1)
par = (m % 2) @ (1 << np.arange(9))
inner = (m[:, :6] // 2) @ (1 << np.arange(6))
layers = [np.where(length == l)[0] for l in (12, 11, 11, 10)]
rows = [[quad[int(par[i]) | (flag << 9)] | (int(inner[i]) << 67) for i in I]
        for flag, I in enumerate(layers)]
pairs = list(it.combinations_with_replacement(range(64), 2))

def insert(B, r):
    while r > 1:
        p = r.bit_length() - 1
        if not B[p]:
            B[p] = r
            return True
        r ^= B[p]
    return not r

def append_rows(B, rr):
    return all(insert(B, r) for r in rr)

def quotient_rows(base, rr):
    B = base.copy()
    if not append_rows(B, rr):
        return [1]
    return [r for p, r in enumerate(B) if r and not base[p]]

results = []
weighted = 0
for n, (p, weight) in enumerate(data):
    loc = ((-m @ C[E + p]) % 4) @ pw
    prefix = [r for r, a in zip(rows[0], loc[layers[0]]) if a == 0]
    B = [0] * 73
    assert append_rows(B, prefix)
    bucket = []
    for flag in (1, 2, 3):
        groups = [[] for _ in range(64)]
        for a, r in zip(loc[layers[flag]], rows[flag]):
            groups[a].append(r)
        bucket.append([quotient_rows(B, g) for g in groups])
    first = []
    for rr in bucket[0]:
        base = B.copy()
        ok = append_rows(base, rr)
        first.append(base if ok else None)
    survivors = []
    for i, (x, y) in enumerate(pairs):
        if first[x] is None:
            continue
        b = first[x].copy()
        if append_rows(b, bucket[1][y]) and append_rows(b, bucket[2][add[x, y]]):
            survivors.append(i)
    results.append(survivors)
    weighted += weight * len(survivors)
    print(n, p, "weight", weight, "prefix rank", sum(bool(r) for r in B),
          "quadratic survivors", len(survivors), flush=True)

Path("egz23_quadratic_survivors.json").write_text(json.dumps(results))
print("consistent quadratics:", sum(map(len, results)), "/", len(data)*len(pairs),
      "representative pairs;", weighted, "/", sum(n for _, n in data)*len(pairs),
      "original pairs")
if sum(map(len, results)) <= 100:
    print("surviving (prefix index, x, y):",
          [(n, *pairs[i]) for n, ss in enumerate(results) for i in ss])
```
