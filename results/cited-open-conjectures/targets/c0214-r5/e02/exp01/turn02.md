```python
from math import comb, factorial, lcm, prod
from fractions import Fraction
import numpy as np
import sympy as sp

def sweep(w):
    # U = ideals without the marked cell (1,w). Ideals containing it
    # are another copy of U, indexed by everything below their first row.
    S = sorted(tuple(k for k in range(w-1,0,-1) if m & (1 << (k-1)))
               for m in range(1 << (w-1)))
    ix = {p:i for i,p in enumerate(S)}
    d = len(S)
    edges = {}
    for i,p in enumerate(S):
        for r in range(len(p)+1):
            v = p[r]+1 if r<len(p) else 1
            if v>=w or (r and v>=p[r-1]):
                continue
            q = p[:r]+(v,)+p[r+1:]
            s,t = edges.setdefault((r,v),([],[]))
            s.append(i)
            t.append(ix[q])
    rev = [(np.array(s),np.array(t)) for _,(s,t) in sorted(edges.items(),reverse=True)]

    # Z_UM = D Z, where D deletes the first row and Z is zeta on U.
    # The marked-count polynomial Q(y) has moments L(a)=integral y^a Q(y)dy:
    # each b_ij contributes (-1)^(i+j) binom(i+j,i)(1-y)^i y^j.
    # Thus (1-y) Z Q + y Q Z = D Z. Expanding in (1-y) gives
    # H_0=D and H_{k+1}=H_k-Z H_k Z^{-1}.
    H = []
    h = np.zeros((d,d),dtype=object)
    h[np.arange(d),[ix[p[1:]] for p in S]] = 1
    while h.any():
        H.append(h)
        assert len(H) <= w*(w+1)//2
        g = h.copy()
        for s,t in rev:
            g[s,:] += g[t,:]
        for s,t in rev:
            g[:,t] -= g[:,s]
        h = h-g
    K = len(H)-1
    def included(p,q):
        return len(p)<=len(q) and all(v<=u for v,u in zip(p,q))
    def connected(p,q):
        lam = (w,)+q
        spans = [(r, r+(p[r] if r<len(p) else 0)+1, r+v)
                 for r,v in enumerate(lam) if r>=len(p) or p[r]<v]
        return all(s==r+1 and max(a,c)<=min(b,e)
                   for (r,a,b),(s,c,e) in zip(spans,spans[1:]))
    valid = np.array([[included(p[1:],q) for q in S] for p in S])
    conn = np.array([[ok and connected(p,q) for q,ok in zip(S,row)]
                     for p,row in zip(S,valid)])
    nonzero = np.zeros((d,d),dtype=bool)
    for h in H:
        nonzero |= (h!=0)
    assert np.array_equal(nonzero,conn)

    # Coefficients of (1+z)^K Q(z/(1+z)). If nonnegative,
    # Q(y) is nonnegative on [0,1], certifying every extension length.
    bern_bad = np.zeros_like(conn)
    for j in range(K+1):
        col = sum(comb(K-k,j)*H[k] for k in range(K-j+1))
        bern_bad |= (col<0)
    M = lcm(*range(1,K+2))
    L0 = sum((M//(k+1))*h for k,h in enumerate(H))
    assert np.array_equal(L0>0,conn)
    mn = min(L0[conn])
    r,c = np.argwhere(conn & (L0==mn))[0]
    print("width",w,"base intervals",int(valid.sum()),"connected",int(conn.sum()),
          "degree bound attained",K,"negative Bernstein cases",int(bern_bad.sum()),
          "min L0",Fraction(mn,M),"at",(w,)+S[c],S[r],flush=True)

    # If the density certificate fails, test the actual moment numerator.
    bad = np.argwhere(bern_bad)
    if len(bad):
        x = sp.Symbol("a")
        fallback = np.zeros_like(conn)
        f = [1]
        for k in range(K,-1,-1):
            if k==K:
                C = [np.zeros((d,d),dtype=object) for _ in range(K+1)]
            for j,coeff in enumerate(f):
                C[j] += (factorial(k)*coeff)*H[k]
            f = [u+(k+1)*v for u,v in zip([0]+f,f+[0])]
        for u in C:
            fallback |= (u<0)
        hard = np.argwhere(fallback & bern_bad)
        print("moment numerators needing root isolation",len(hard),flush=True)
        for r,c in hard:
            P = sp.Poly.from_list([int(u[r,c]) for u in reversed(C)],x)
            roots = P.intervals(inf=0,eps=sp.Rational(1,4))
            probes = {0,1}
            for (lo,hi),_ in roots:
                probes.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
            for a in sorted(probes):
                if P.eval(a)<0:
                    val = Fraction(int(P.eval(a)),prod(a+i for i in range(1,K+2)))
                    print("NEGATIVE",(w+a,)+S[c],S[r],"a",a,"linear",val,flush=True)
                    return False
    return True

for w in (7,9,10):
    if not sweep(w):
        break
```
