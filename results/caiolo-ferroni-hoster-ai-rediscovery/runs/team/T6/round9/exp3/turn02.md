```python
from itertools import combinations
from math import comb, factorial
import numpy as np
import sympy as sp

# Same two presentations, now keeping both class sizes as parameters.
lines = sorted({tuple(sorted((i, j, i ^ j))) for i, j in combinations(range(1,8), 2)})
C = tuple(i for i,L in enumerate(lines) if 1 in L)
T = tuple(lines.index(L) for L in [(1,2,3), (1,4,5), (2,4,6)])
shape = (4,)*7
grid = np.indices(shape, dtype=np.int16)
r = np.full(shape, 7, dtype=np.int16)
for U in range(128):
    z = U.bit_count()
    for i,L in enumerate(lines):
        if any(not (U >> (j-1)) & 1 for j in L):
            z = z + grid[i]
    np.minimum(r, z, out=r)
flat = np.ones(shape, dtype=bool)
for i in range(7):
    f, q = flat.swapaxes(0,i), r.swapaxes(0,i)
    f[:-1] &= q[:-1] < q[1:]
masks = [flat & (r == k) for k in range(8)]
assert all(int(m.sum()) == c for m,c in zip(masks,[1,7,28,84,203,392,427,1]))

def zeta(arr, sizes):
    for i,s in enumerate(sizes):
        w = arr.swapaxes(0,i)
        w[3] += comb(s,2)*w[2] + s*w[1] + w[0]
        w[2] += 2*w[1] + w[0]
        w[1] += w[0]
    return arr

def gamma(m,n,triple):
    sizes = tuple(m if i in triple else n for i in range(7))
    assert 64*sum(sizes)**6 < 2**63
    flags = [None]*64
    def visit(mask, last, arr):
        flags[mask] = int(arr.flat[-1])
        for k in range(last+1, 7):
            visit(mask | 1<<(k-1), k, zeta(arr*masks[k],sizes))
    visit(0,0,np.ones(shape, dtype=np.int64))
    assert (flags[1],flags[2]) == (sum(sizes),comb(sum(sizes),2))
    for j in range(6):
        for S in range(64):
            if S & 1<<j:
                flags[S] -= flags[S ^ 1<<j]
    g = tuple(sum(flags[63^S] for S in range(32)
                  if not S & (S<<1) and S.bit_count()==k) for k in range(4))
    signed = np.ones(shape, dtype=np.int64)
    for i,s in enumerate(sizes):
        w = [1,-s,comb(s,2),-comb(s-1,2)]
        sh = [1]*7
        sh[i] = 4
        signed *= np.array(w,dtype=np.int64).reshape(sh)
    assert g[0] == -int(signed[r==7].sum())
    return g

u,v = sp.symbols("u v")  # m=3+u, n=3+v
Q = lambda z: sp.Poly(z,u,v,domain=sp.QQ)
def basis(x,k):
    return sp.prod(x-j for j in range(k))/factorial(k)
B = [[Q(basis(u,i))*Q(basis(v,j)) for j in range(9)] for i in range(7)]
def differences(a):
    d = []
    while a:
        d.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return d

families = {}
for name,triple in [('C',C),('T',T)]:
    # Separate degree bounds: three large classes contribute at most 2 each
    # in m, and four other classes contribute at most 2 each in n.
    samples = [[gamma(3+i,3+j,triple) for j in range(9)] for i in range(7)]
    P = []
    for k in range(4):
        rows = [differences([g[k] for g in row]) for row in samples]
        p = Q(0)
        for j in range(9):
            for i,h in enumerate(differences([row[j] for row in rows])):
                p += B[i][j]*h
        P.append(p)
    for m,n in [(3,3),(9,6),(10,12),(15,4),(4,16)]:
        expected = gamma(m,n,triple)
        assert tuple(p.eval({u:m-3,v:n-3}) for p in P) == expected
    a,b,c,d = P
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    sep8 = -(512*a-64*b+8*c-d)
    sep4 = 64*a-16*b+4*c-d
    print(name, "(total,u,v) degrees of Gamma coefficients and discriminant:",
          [(p.total_degree(),p.degree(u),p.degree(v)) for p in [*P,D]])
    for tag,p in zip(["a","b","c","d","-512G(-1/8)","64G(-1/4)","disc"],
                     [*P,sep8,sep4,D]):
        print(name, tag, "number of nonzero/negative coefficients; minimum nonzero; constant:",
              len(p.terms()),sum(h<0 for h in map(int,[]) ) if False else
              sum(1 for h in p.coeffs() if h<0),min(p.coeffs()),p.eval({u:0,v:0}),flush=True)
    leading = [Q(sum(h*u**i*v**j for (i,j),h in p.terms()
                     if i+j==p.total_degree())) for p in P]
    print(name,"leading homogeneous a:",sp.factor(leading[0].as_expr()),
          "leading Gamma proportional to (1,57,230,61):",
          [p==k*leading[0] for k,p in zip([1,57,230,61],leading)])
    families[name] = P
print("C minus T divided by (m-n)^3:")
for p,q in zip(families["C"],families["T"]):
    div,rem = (p-q).div(Q((u-v)**3))
    print("remainder:",rem.as_expr(),"quotient:",div.as_expr(),flush=True)
```
