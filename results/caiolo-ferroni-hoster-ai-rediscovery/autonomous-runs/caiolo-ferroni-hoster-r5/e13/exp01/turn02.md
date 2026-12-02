```python
from itertools import product
from math import comb
import numpy as np
from scipy.sparse import csr_matrix, eye
import sympy as sp

def projective(r):
    return np.array([v for v in product(range(3), repeat=r)
                     if next((a for a in v if a), 0) == 1], dtype=np.int16)

P = projective(3)
Z = np.zeros_like(P)
columns = np.vstack([np.hstack(v) for v in [(P,Z),(Z,P),(P,P),(P,-P)]]) % 3
x = sp.symbols("x")

def direct_inverse(s,t,p):
    ids = list(range(26)) + [26+i for i in range(13) if (s>>i)&1] + [
        39+i for i in range(13) if (t>>i)&1]
    D = columns[ids].copy()
    if p is not None:
        assert p in ids
        u = columns[p]
        j = int(np.flatnonzero(u)[0])
        D = np.delete((D - D[:,j,None]*u*u[j]) % 3, j, axis=1)
        D = D[np.any(D,axis=1)]
        lead = D[np.arange(len(D)),(D != 0).argmax(axis=1)]
        D = np.unique((D*lead[:,None]) % 3,axis=0)
    r = D.shape[1]

    # Generate spans bottom-up by adjoining one column, represented by
    # their annihilators. This builds the quotient directly for contractions.
    normals = projective(r)
    orth = [int.from_bytes(v.tobytes(),"little") for v in
            np.packbits(D @ normals.T % 3 == 0,axis=1,bitorder="little")]
    layer = {(1 << len(normals))-1}
    L = []
    for k in range(r+1):
        traces = sorted(sum(1<<j for j,o in enumerate(orth) if a&o == a)
                        for a in layer)
        assert len(set(traces)) == len(layer)
        L.append(np.array(traces,dtype=np.uint64))
        if k != r:
            layer = {a&o for a in layer for o in orth if a&o != a}
    assert layer == {0} and list(map(len,(L[0], L[1], L[-1]))) == [1,len(D),1]

    zeta, mu = {}, {}
    for j in range(r+1):
        mu[j,j] = zeta[j,j] = eye(len(L[j]),format="csr",dtype=np.int64)
        for i in reversed(range(j)):
            xx, yy = [], []
            for off in range(0,len(L[i]),128):
                v = L[i][off:off+128,None]
                a,b = np.nonzero((v & L[j]) == v)
                xx.append(off+a)
                yy.append(b)
            a,b = np.concatenate(xx),np.concatenate(yy)
            zeta[i,j] = csr_matrix((np.ones(len(a),dtype=np.int64),(a,b)),
                                   shape=(len(L[i]),len(L[j])))
            mu[i,j] = -zeta[i,j]
            for k in range(i+1,j):
                mu[i,j] -= mu[i,k] @ zeta[k,j]

    # Top column of -bar(lambda)^(-1). For a rank-d interval,
    # [x^ell]lambda/(x-1) = (-1)^(d+1) sum_{h=0}^ell mu_{i,i+h} zeta_{i+h,j}.
    H = {r:np.ones((1,1),dtype=np.int64)}
    for i in reversed(range(r)):
        H[i] = np.zeros((len(L[i]),r-i),dtype=np.int64)
        for j in range(i+1,r+1):
            d = j-i
            width = H[j].shape[1]
            cum = np.zeros((len(L[i]),width),dtype=np.int64)
            for ell in range(d):
                k = i+ell
                cum += mu[i,k] @ (zeta[k,j] @ H[j])
                H[i][:,ell:ell+width] += (-1)**(d+1) * cum

    h = tuple(map(int,H[0][0]))
    assert h == h[::-1] and h[0] == (-1)**r * int(mu[0,r][0,0])
    g0 = h[0]
    g1 = h[1]-(r-1)*g0
    g2 = h[2]-comb(r-1,2)*g0-(r-3)*g1
    F = sp.Poly.from_list(h[::-1],x,domain=sp.QQ)
    assert F.as_expr() == sp.expand(sum(g*x**i*(1+x)**(r-1-2*i)
                                         for i,g in enumerate((g0,g1,g2))))
    seq = F.sturm()
    def variations(vals):
        signs = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    V = tuple(variations(vals) for vals in (
        [q.LC()*(-1)**q.degree() for q in seq],
        [q.eval(0) for q in seq],
        [q.LC() for q in seq]))
    print((s,t,p),"points",len(D),"H ascending",h,"gamma",(g0,g1,g2),
          "Delta",g1*g1-4*g0*g2,"gcd degree",F.gcd(F.diff()).degree(),
          "Sturm variations",V,flush=True)

for case in [(0,0,None),(0,0,0),(8191,8191,None),(31,8175,30),
             (8191,8191,0),(15,15,None),(15,15,4),
             (187,1820,None),(126,1445,None)]:
    direct_inverse(*case)
```
