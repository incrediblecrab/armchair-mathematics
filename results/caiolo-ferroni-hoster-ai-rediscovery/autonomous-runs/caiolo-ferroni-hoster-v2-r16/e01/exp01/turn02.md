```python
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("q,s", sp.ZZ)  # s = m-1
one, zero = R.one, R.zero

def gaussian(n):
    rows = [[one]]
    for i in range(1, n+1):
        p = rows[-1]
        rows.append([one] + [p[a-1] + q**a*p[a] for a in range(1,i)] + [one])
    return rows

A = gaussian(7)

def reduced_kernel(d, e):
    # Sign-twisted reverse characteristic factors are L*x-1.
    # Remove one x-1 to implement the reduced kernel off the diagonal.
    L = [q**i for i in range(d)] + [one, s][:e]
    L.remove(one)
    p = [one]
    for h in L:
        z = [zero]*(len(p)+1)
        for k,f in enumerate(p):
            z[k] -= f
            z[k+1] += h*f
        p = z
    return p

K = {(d,e):reduced_kernel(d,e) for d in range(8) for e in range(3) if d+e}
H = {(0,0):[one]}
for i in range(8):
    for j in range(3):
        if not i+j:
            continue
        p = [zero]*(i+j)
        for a in range(i+1):
            for c in range(j+1):
                if (a,c)==(i,j):
                    continue
                count = A[i][a]*(s+1 if (j,c)==(2,1) else one)
                for k,f in enumerate(H[a,c]):
                    for ell,h in enumerate(K[i-a,j-c]):
                        p[k+ell] += count*f*h
        H[i,j] = p

def signstats(f, shift=False):
    coeff = {}
    for (i,j), z in f.items():
        z = int(z)
        if shift:
            for a in range(i+1):
                w = z*comb(i,a)*2**(i-a)
                for c in range(j+1):
                    ac = (a,c)
                    coeff[ac] = coeff.get(ac,0) + w*comb(j,c)*2**(j-c)
        else:
            coeff[i,j] = z
    pos = [z for z in coeff.values() if z>0]
    return (len(pos), sum(z<0 for z in coeff.values()), min(pos) if pos else None,
            coeff.get((0,0),0))

for b in (7,5):
    n = b+1
    p = H[b,2].copy()
    g = []
    for k in range(n//2+1):
        g.append(p[k])
        for ell in range(n-2*k+1):
            p[k+ell] -= comb(n-2*k,ell)*g[k]
    assert not any(p) and g[0] == q**comb(b,2)*s
    def at_base(f):
        return sum(int(z)*2**(i+j) for (i,j),z in f.items())
    print("b =", b, "direct incidence-inverse gamma at (q,m)=(2,3):",
          [sp.Rational(at_base(f),at_base(g[0])) for f in g])
    print("raw gamma (positive terms, negative terms):", [signstats(f)[:2] for f in g])
    for k in range(1,len(g)-1):
        f = g[k]**2 - 4*g[k-1]*g[k+1]
        print("k =", k, "gap g_k^2-4*g_(k-1)*g_(k+1); "
              "(positive terms, negative terms, least positive coeff, constant)")
        print("  in q,m-1:", signstats(f), "  in q-2,m-3:", signstats(f,True))
```
