```python
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial
import numpy as np

def dilate(part, s):
    return tuple(s * a - j for a in part for j in range(s))

def ribbon_density(lam, mu):
    mu = mu + (0,) * (len(lam) - len(mu))
    lengths = [a-b for a, b in zip(lam, mu)]
    assert lengths[0] > 0 and min(lengths) >= 0
    off = list(accumulate([0] + lengths))
    n = off[-1]
    tip = 1 << (lengths[0]-1)
    masks = []

    def ideals(i, prev, mask):
        if i == len(lam):
            masks.append(mask)
            return
        for a in range(mu[i], min(lam[i], max(0, prev-1)) + 1):
            ideals(i+1, a, mask | (((1 << (a-mu[i]))-1) << off[i]))

    ideals(0, lam[0]+1, 0)
    masks.sort(key=int.bit_count)
    ix = {m: i for i, m in enumerate(masks)}
    yes = [i for i, m in enumerate(masks) if m & tip]
    yi = {i: j for j, i in enumerate(yes)}
    ranks = [masks[i].bit_count() for i in yes]
    yes = np.array(yes, dtype=np.intp)
    edges, upper_edges = [], []
    for c in range(n):
        bit = 1 << c
        src, dst, us, ud = [], [], [], []
        for j, m in enumerate(masks):
            if m & bit and (i := ix.get(m ^ bit)) is not None:
                src.append(i)
                dst.append(j)
                if (m ^ bit) & tip:
                    us.append(yi[i])
                    ud.append(yi[j])
        edges.append((np.array(src, dtype=np.intp), np.array(dst, dtype=np.intp)))
        if us:
            upper_edges.append((np.array(us, dtype=np.intp), np.array(ud, dtype=np.intp)))

    # G[q,J]: strict q-step chains from a tip-containing J to the full ideal.
    G = []
    g = np.zeros(len(yes), dtype=object)
    g[-1] = 1
    while g.any():
        G.append(g)
        z = g.copy()
        for src, dst in reversed(upper_edges):
            z[src] += z[dst]
        g = z - g

    choose = [[comb(i,j) for j in range(i+1)] for i in range(n+1)]
    B = [0] * n
    chains = [0] * (n+1)
    f = np.zeros(len(masks), dtype=object)
    f[0] = 1
    for p in range(n):
        if not f.any():
            break
        z = f.copy()
        for src, dst in edges:
            z[dst] += z[src]
        crossing = z[yes]
        f = z - f
        f[yes] = 0
        lo = bisect_left(ranks, p+1)
        for q, g in enumerate(G):
            k = p+q+1
            if k > n:
                break
            hi = bisect_right(ranks, n-q)
            if hi <= lo:
                break
            count = int(crossing[lo:hi] @ g[lo:hi])
            if not count:
                continue
            chains[k] += count
            coeff = (-1)**(k-1) * choose[k-1][q] * count
            for u, b in enumerate(choose[n-k]):
                B[q+u] += coeff * b

    def moment(e, h):
        return Fraction(sum(b * factorial(e+i) * factorial(h+n-1-i)
                            for i, b in enumerate(B) if b), factorial(e+h+n))

    s0 = sum(Fraction((-1)**(k-1)*chains[k], k) for k in range(1, n+1))
    assert chains[1] == 1 and chains[n] > 0 and moment(0,0) == s0
    a = next(i for i, b in enumerate(B) if b)
    z = next(i for i, b in enumerate(reversed(B)) if b)
    print("cells, ideals, endpoint orders, negative/interior-zero density coefficients:",
          n, len(masks), (a,z), (sum(b<0 for b in B), B[a:n-z].count(0)))
    print("core slope:", s0, "slope after 16E+16N:", moment(16,16), flush=True)
    if any(b < 0 for b in B):
        print("B =", B)
        for L in (16,32,64,128,256):
            v, e = min((moment(e,L-e),e) for e in range(L+1))
            print("at length", L, "minimum", v, "for E,N =", e, L-e, flush=True)
            if v < 0:
                break
    return s0

cases = []
for core, stop in [((4,3,1),4), ((5,4,2,1),3)]:
    for s in range(1, stop+1):
        cases.append((f"{core}/(2) dilation {s}", dilate(core,s), dilate((2,),s)))
cases += [
    ("near-cancellation core", (15,14,13,12,11,8,7,5,3,1), (10,9,6,4,2)),
    ("width-13 staircase core", tuple(range(13,0,-1)), ()),
]
for label, lam, mu in cases:
    print(label, flush=True)
    s0 = ribbon_density(lam,mu)
    if label == "near-cancellation core":
        assert s0 == Fraction(88420,5822723907)
    if label == "width-13 staircase core":
        assert s0 == Fraction(2**13,13*comb(26,13))
```
