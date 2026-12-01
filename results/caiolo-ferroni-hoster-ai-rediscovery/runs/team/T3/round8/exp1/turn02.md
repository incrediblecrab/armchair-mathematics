```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd

points = list(product(range(3), repeat=2))
forms = [(1, 0), (0, 1), (1, 1), (1, -1)]
cols = [tuple(int((a*x+b*y) % 3 == c) for x,y in points)
        for a,b in forms for c in range(3)]
cols += [tuple(int(v == u) for v in points) for u in [(0,0),(1,0),(0,1)]]
N = 1 << len(cols)
E, L = N-1, (1 << 12)-1
parity = [(-1)**m.bit_count() for m in range(N)]

def ranks(p):
    # Fraction-free elimination over Z for Q; ordinary elimination for F3.
    result = [0]*N
    def dfs(i, mask, basis):
        result[mask] = len(basis)
        for k in range(i,len(cols)):
            v = cols[k]
            for j,w in sorted(basis.items()):
                if v[j]:
                    a,b = w[j],v[j]
                    v = tuple(a*s-b*t for s,t in zip(v,w))
                    if p:
                        v = tuple(s % p for s in v)
                    else:
                        h = gcd(*v)
                        if h > 1:
                            v = tuple(s//h for s in v)
            j = next((j for j,t in enumerate(v) if t), None)
            dfs(k+1, mask | (1 << k), basis if j is None else basis | {j:v})
    dfs(0,0,{})
    return result

def theorem41(raw, r):
    rk = [min(v,r) for v in raw]
    cl = list(range(N))
    for j in range(len(cols)):
        bit = 1 << j
        for m in range(N):
            if rk[m | bit] == rk[m]:
                cl[m] |= bit
    flats = sorted(set(cl), key=rk.__getitem__)
    H = {i:[0]*r for i in flats}
    H[0][0] = 1
    line_to_top = None
    for i in flats:
        if i == E:
            break
        # Crosscut formula in the contraction by i, keeping parallel
        # ground elements: summing (-1)^|A| by closure gives mu(i,j).
        mus = Counter()
        avail = E ^ i
        a = avail
        while True:
            mus[cl[i | a]] += parity[a]
            if not a:
                break
            a = (a-1) & avail
        assert sum(mus.values()) == 0 and mus[i] == 1
        for j,mu in mus.items():
            gap = rk[j]-rk[i]
            if not gap:
                continue
            w = mu*(-1)**gap
            assert w > 0
            if i == 0:
                H[j][0] += w
            if i == L and j == E:
                line_to_top = (gap, mu, H[i][:max(1,rk[i])])
            for s in range(1,gap):
                for k in range(max(1,rk[i])):
                    H[j][s+k] += w*H[i][k]
    return H[E], line_to_top

expected = {
    "Q": (2725,396308,3561018,3452992),
    "F3": (987,129355,1135366,1093972)
}
R = {}
for field,p in (("Q",0),("F3",3)):
    R[field] = ranks(p)
    raw = R[field]
    h, line = theorem41(raw,8)
    g = expected[field]
    assert h == [sum(a*comb(7-2*j,k-j) for j,a in enumerate(g)
                     if 0 <= k-j <= 7-2*j) for k in range(8)]
    print(field,"rank-8 H* from 4.1:",h,"line-flat (gap,mu,H_lower):",line)
    print(field,"untruncated coloops:",[i for i in range(len(cols))
                                       if raw[E ^ (1<<i)] < raw[E]])
for r in (7,8,9):
    hist = Counter(min(a,r)-min(b,r) for a,b in zip(R["Q"],R["F3"]))
    print("best restriction, cap",r,"subset rank-loss histogram",sorted(hist.items()))
bench = Fraction(416108675206865691753305,43218951757266042081)
s = Fraction(761899719272148281455,97155070713177708)
q = Fraction(5477284824222679025557,553355428626064000)
print("best score / matched Q / benchmark",float(s),float(q),float(bench))
print("percent reduction vs Q / benchmark",float(100*(1-s/q)),float(100*(1-s/bench)))
```
