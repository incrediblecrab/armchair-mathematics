```python
from math import comb, prod
from functools import lru_cache

B = (4, 24, 24, 24, 24, 24, 24)
L = (4, 4, 4, 3, 4, 4, 4)
assert 7*24 + sum(B) + sum(L) == 343

# Try to close the carry on link 2 with exactly 23 terms and no outgoing
# residue, regardless of its parameters. Link 1 supplies the incoming carry.
witness = {}
for s in range(5):
    u = 2 + 5*s
    choices = [(23-b, b, 0) for b in range(0, 24, 5)
               if (23-2*b+u) % 25 == 0]
    assert len(choices) == 1
    P = [(0, 0, 0), (14, 16, 2), choices[0]] + [(15, 15, 0)]*4
    incoming = [0, 0, u, 0, 0, 0, 0]
    assert sum(map(sum, P)) == 175
    for i, (a, b, m) in enumerate(P):
        assert 0 <= a <= 24 and 0 <= b <= B[i] and 0 <= m <= L[i]
        assert (a-b+m+incoming[i]) % 25 == 0
        for t in range(5):
            for h in range(5):
                if i != 1 or (t+2*h) % 5 == s:
                    assert (5*t*b+(1+5*h)*m) % 25 == incoming[(i+1) % 7]
    weight = prod(comb(24,a)*comb(B[i],b)*comb(L[i],m)
                  for i,(a,b,m) in enumerate(P))
    witness[s] = weight
    print("class, incoming, link2 (a,b,m), indexed subtotal:",
          s, u, choices[0], weight)
print("words per class, total words, uniform lower bound:",
      5*25**6, 25**7, min(witness.values()))

# Independent full weighted transfer. Pack polynomial coefficients in base
# 2^344: for a fixed starting carry each indexed selection has at most one
# path, so every partial coefficient is at most 2^343.
W = 344
MASK = (1 << (176*W)) - 1
DIGIT = (1 << W) - 1

@lru_cache(None)
def matrix(Bi, Li, t, h):
    rows = []
    for u in range(25):
        row = {}
        for b in range(Bi+1):
            for m in range(Li+1):
                a = (b-m-u) % 25
                v = (5*t*b+(1+5*h)*m) % 25
                c = comb(24,a)*comb(Bi,b)*comb(Li,m)
                row[v] = row.get(v, 0) + (c << (W*(a+b+m)))
        rows.append(row)
    return rows

def full_count(ts, hs):
    fs = [matrix(B[i], L[i], ts[i], hs[i]) for i in (1,2,3,4,5,6,0)]
    total = 0
    for start in sorted(set().union(*(row.keys() for row in fs[-1]))):
        d = {start: 1}
        for f in fs:
            nxt = {}
            for u, p in d.items():
                for v, poly in f[u].items():
                    nxt[v] = nxt.get(v, 0) + p*poly
            d = {v: p & MASK for v,p in nxt.items()}
        total += (d.get(start, 0) >> (175*W)) & DIGIT
    assert total >= witness[(ts[1]+2*hs[1]) % 5]
    return total

zero = (0,)*7
for s in range(5):
    ts = (0,s,0,0,0,0,0)
    print("full N175", ts, zero, full_count(ts, zero), flush=True)
ts, hs = (0,1,2,3,4,1,2), (0,0,1,2,3,4,0)
print("full N175", ts, hs, full_count(ts, hs), flush=True)
```
