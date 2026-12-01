```python
from collections import defaultdict
from fractions import Fraction
from math import comb
import numpy as np

A, B, C = 0x00f, 0x0f0, 0x1f00
e = 1 << 13
N = 2*e

def occupancy(h):
    return tuple((h & b).bit_count() for b in (A, B, C))

rk = [min(7, sum(min(v, cap) for v, cap in zip(occupancy(h), (2, 3, 4))))
      for h in range(e)]
cl = [sum(1 << i for i in range(13) if rk[h | (1 << i)] == rk[h])
      for h in range(e)]
five = [h for h in range(e) if rk[h] == 5 and cl[h] == h]
types = defaultdict(list)
for h in range(e):
    if rk[h] == 6 and cl[h] == h:
        types[occupancy(h)].append(h)

# Independent of the flag calculation: Props. 4.6 and 4.7 on labelled flats.
def dual_chow(selected):
    r = np.array(rk + [v + int(v < 7 and c not in selected)
                       for v, c in zip(rk, cl)], dtype=np.int8)
    flat = np.ones(N, dtype=bool)
    for i in range(14):
        s = 1 << i
        a = r.reshape(-1, 2*s)
        flat.reshape(-1, 2*s)[:, :s] &= a[:, :s] < a[:, s:]
    Z = []
    for k in range(8):
        ids = np.flatnonzero(flat & (r == k))
        F = np.zeros((len(ids), k+1), dtype=object)
        if k == 0:
            assert ids.tolist() == [0]
            F[0, 0] = 1
        for j in range(k):
            gap = k-j
            contribution = (-1)**(gap+1) * Z[j][ids]
            for t in range(gap+1):
                F[:, t:t+j+1] += contribution
        if k == 7:
            assert ids.tolist() == [N-1]
            H = F[0].copy()
            for j in range(k):
                H[k-j:] += (-1)**(k-j) * Z[j][-1]
            assert H[-1] == 0 and H[:-1].tolist() == H[-2::-1].tolist()
            return tuple(H[:-1])
        z = np.zeros((N, k+1), dtype=object)
        z[ids] = F
        for i in range(14):
            s = 1 << i
            a = z.reshape(-1, 2*s, k+1)
            a[:, s:] += a[:, :s]
        Z.append(z)

def gamma(H):
    g = []
    for j in range(4):
        g.append(H[j] - sum(v*comb(6-2*i, j-i) for i, v in enumerate(g)))
    return tuple(g)

def margins(g):
    a,b,c,d = g
    return (d, a-b+c-d, -1000*a+100*b-10*c+d, a)

g0 = gamma(dual_chow(set()))
assert g0 == (835, 57592, 260321, 75270)
print("rank-5 budget:", len(five), "free margins:", margins(g0))
loss = []
for typ, hs in sorted(types.items()):
    h = hs[0]
    cost = sum(f & h == f for f in five)
    assert cost > 0
    D = tuple(v-w for v,w in zip(gamma(dual_chow({h})), g0))
    loss.append((typ, tuple(Fraction(-v, cost) for v in margins(D))))
    print("occupancy, multiplicity, rank-5 cost, delta:", typ, len(hs), cost, D)

# In any compatible pack the rank-5 flats charged to different H are disjoint.
# Thus sum of costs <= len(five), with no assumptions about seeds or lex order.
for j, name in enumerate(("leading", "G(-1)", "-1000G(-1/10)", "constant")):
    rate = max(Fraction(0), *(v[j] for _,v in loss))
    bound = margins(g0)[j] - len(five)*rate
    tight_types = [typ for typ,v in loss if v[j] == rate]
    print(name, "max loss per rank-5 flat", str(rate), "types", tight_types,
          "all-pack lower bound", str(bound))

full = {0x1f0f,0x7f0,0x1ff,0x63f,0x183f,0xa5f,0x145f,0x129f,0xc9f,0x126f,0xc6f,0xaaf}
H = dual_chow(full)
print("full-pack H* by augmented recursion:", H)
assert H == (784, 57888, 460972, 874990, 460972, 57888, 784)
```
