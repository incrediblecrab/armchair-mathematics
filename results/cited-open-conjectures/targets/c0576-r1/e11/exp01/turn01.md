```python
from itertools import combinations, combinations_with_replacement, product
from shutil import which
import numpy as np
import sympy as sp

# Construct the actual affine flats, without using orbit multiplicities.
E = tuple(range(8))
U = (0, 1, 2, 3)
dirs = sorted({tuple(sorted((0, i, j, i ^ j))) for i, j in combinations(E[1:], 2)})
planes = sorted({tuple(sorted(x ^ t for x in W)) for W in dirs for t in E})
lines = list(combinations(E, 2))
above = {L: [H for H in planes if set(L) <= set(H)] for L in lines}
assert (len(lines), len(planes)) == (28, 14) and all(len(h) == 3 for h in above.values())

a, s = sp.symbols("a s")
b, c, u = sp.symbols("b0:8"), sp.symbols("c0:7"), sp.symbols("u0:4")
def C2(x): return x*(x-1)/2
def C3(x): return x*(x-1)*(x-2)/6
def direction(H): return tuple(sorted(x ^ H[0] for x in H))
def unpaired(on):
    ch = {H: c[dirs.index(direction(H))] +
          (on*(1 if H == U else -1)*s if direction(H) == U else 0) for H in planes}
    V = a**3 - sum(x**3 for x in ch.values())
    P = C3(a-1) - sum(C3(x) for x in ch.values())
    for L, hs in above.items():
        v = L[0] ^ L[1]
        x = b[v] + (on*(1 if L[0] < 4 else -1)*u[v] if v < 4 else 0)
        d = a + 2*x - sum(ch[H] for H in hs)
        V += 2*x**3 - 3*d*x**2
        P += (1-d)*C2(x) + 2*C3(x)
    return V, P
V0, P0 = unpaired(0)
V1, P1 = unpaired(1)
cu = c[dirs.index(U)]
lossV, lossP = -cu*s**2, -(cu-1)*s**2
for v in (1, 2, 3):
    d = a + 2*b[v] - sum(c[i] for i,W in enumerate(dirs) if v in W)
    lossV += 4*b[v]*s*u[v] - (4*b[v]+2*d)*u[v]**2
    lossP += (4*b[v]-2)*s*u[v] - (4*b[v]+2*d-2)*u[v]**2
res = (sp.expand(V1-V0-6*lossV), sp.expand(P1-P0-lossP))
assert res == (0, 0)
print("symbolic residuals (V, P):", res, "; C++ compiler:", which("c++"), flush=True)

# Endpoint enumeration: order the four exterior directions by height (their
# permutation group is S4), and order the two cosets by (plane, line triple).
edges = list(combinations(range(4), 2))
ii, jj, kk = np.array([(j^k, j, k) for j,k in edges]).T
ii -= 1
def n2(x): return x*(x-1)//2
def n3(x): return x*(x-1)*(x-2)//6
def small(A):
    G = np.array(list(product(range(A//2+1), repeat=6)), dtype=np.int64)
    Isum = np.stack([G[:,ii == i].sum(1) for i in range(3)], axis=1)
    Osum = np.stack([G[:,(jj == j)|(kk == j)].sum(1) for j in range(4)], axis=1)
    planeV = A**3 - 2*(G**3).sum(1)
    planeP = n3(A-1) - 2*n3(G).sum(1)
    kept = big = neg = hits = 0
    best = None
    samples = []
    for outer in combinations_with_replacement(range(A//4+1), 4):
        o = np.array(outer)
        od = A + 2*o - Osum
        ok0 = (od >= 0).all(1) & (G >= 2*np.maximum(o[jj],o[kk])).all(1)
        Vbase = planeV + 4*(2*o**3 - 3*od*o**2).sum(1)
        Pbase = planeP + 4*((1-od)*n2(o) + 2*n3(o)).sum(1)
        side = []
        for h in range(A+1):
            for x in product(range(h//2+1), repeat=3):
                q, t = A-sum(outer)-sum(x), h-sum(x)
                if q < 0 or t < 0: continue
                z = np.array(x)
                d = A + 2*z - h - Isum
                w = G - z[ii] - o[jj] - o[kk]
                ok = ok0 & (d >= 0).all(1) & (w >= 0).all(1)
                ok &= t*t+(w*w).sum(1) <= q*q
                if ok.any():
                    V = -h**3 + 2*(2*z**3-3*d*z**2).sum(1)
                    P = -n3(h) + 2*((1-d)*n2(z)+2*n3(z)).sum(1)
                    side.append((h,x,ok,V,P))
        for k,(h,x,ok,V,P) in enumerate(side):
            for l in range(k+1):
                g,y,ok2,W,R = side[l]
                if h+g > A: continue
                sel = ok & ok2 & (G >= (np.array(x)+np.array(y))[ii]).all(1)
                idx = np.flatnonzero(sel)
                if not idx.size: continue
                vs = Vbase[idx]+V[idx]+W[idx]
                ps = Pbase[idx]+P[idx]+R[idx]
                both = (vs >= 1) & (ps <= -1)
                kept += idx.size
                big += int((vs >= 1).sum())
                neg += int((ps <= -1).sum())
                hits += int(both.sum())
                if (vs >= 1).any():
                    m = int(ps[vs >= 1].min())
                    best = m if best is None else min(best,m)
                for n in np.flatnonzero(both)[:max(0,3-len(samples))]:
                    samples.append((outer,(h,x),(g,y),G[idx[n]].tolist(),int(vs[n]),int(ps[n])))
    print("a, cut, big, P<0, joint, minP(big), samples:",
          A, kept, big, neg, hits, best, samples, flush=True)
for height in range(1,6):
    small(height)
```
