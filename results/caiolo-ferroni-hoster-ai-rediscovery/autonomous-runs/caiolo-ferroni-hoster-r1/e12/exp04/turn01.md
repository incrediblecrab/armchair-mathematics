```python
import numpy as np
import sympy as sp
from math import comb

def twin(toggle):
    lines = ["123","456","157","247","168","348","269","359"]
    if toggle:
        lines.append("789")
    triples = {sum(1 << (int(c)-1) for c in line) for line in lines}
    return np.array([2 if s in triples else min(3, s.bit_count())
                     for s in range(512)], dtype=np.int16)

masks = np.arange(65536)
size = np.array([s.bit_count() for s in range(65536)], dtype=np.int16)
left, right = masks & 255, masks >> 8
R = 11

def dual_lattice(a, b):
    u, v = twin(a), twin(b)
    both = (u[left] == u[left | 256]) & (v[right] == v[right | 256])
    rn = u[left] + v[right] - both
    assert rn[-1] == 5
    rk = size - 5 + rn[65535 ^ masks]
    assert rk[0] == 0 and rk[-1] == R
    flat = np.ones(65536, dtype=bool)
    for i in range(16):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (rk[masks | bit] > rk)
    return rk, [masks[flat & (rk == j)] for j in range(R+1)]

cases = [(0,0), (0,1), (1,1)]
lattices = [dual_lattice(*c) for c in cases]
hyper = [len(levels[R-1]) for _, levels in lattices]
mixed = hyper[2] - 2*hyper[1] + hyper[0]
print("hyperplanes (00,01,11):", hyper, "mixed difference:", mixed, flush=True)
assert mixed == 25

def dual_chow(levels):
    # Solve A P = Z(-x)[:,top], A_FG = (-1)^d (1+x+...+x^d).
    # All coefficients are Python integers; nonflat masks are zero in each transform.
    P = np.zeros((65536, R+1), dtype=object)
    for k, ids in enumerate(levels):
        P[ids, R-k] = (-1)**(R-k)
    for j in range(R, 0, -1):
        width = max(1, R-j)
        assert not np.any(P[levels[j], width:])
        z = np.zeros((65536, width), dtype=object)
        z[levels[j]] = P[levels[j], :width]
        for i in range(16):
            v = z.reshape(-1, 2, 1 << i, width)
            v[:,0] += v[:,1]
        for k in range(j):
            ids, d = levels[k], j-k
            term = z[ids] if d % 2 else -z[ids]
            for t in range(d+1):
                P[ids, t:t+width] += term
    assert P[0,R] == 0
    return list(map(int, P[0,:R]))

x = sp.Symbol("x")
def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a,b in zip(nonzero,nonzero[1:]))

for c, (rk, levels) in zip(cases, lattices):
    h = dual_chow(levels)
    mu = sum((-1)**int(n) for n in size[rk == R])
    assert h == h[::-1] and h[0] == (-1)**R * mu
    g = []
    for j in range((R-1)//2 + 1):
        g.append(h[j] - sum(g[i]*comb(R-1-2*i, j-i) for i in range(j)))
    H = sp.Poly.from_list(h[::-1], x, domain=sp.QQ)
    chain = H.sturm()
    vm = variations([(-1)**p.degree()*sp.sign(p.LC()) for p in chain])
    vz = variations([sp.sign(p.TC()) for p in chain])
    print("toggles", c, "flats by rank", [len(t) for t in levels])
    print("H ascending", h, "gamma ascending", g)
    print("H Sturm V(-inf),V(0):", (vm,vz), "distinct negative roots:", vm-vz,
          "gcd(H,H') degree:", H.gcd(H.diff()).degree(), flush=True)
```
