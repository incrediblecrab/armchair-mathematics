```python
from collections import Counter
from itertools import product
from math import comb

# C_i(y) = y^i + y^(i-2) + ... + y^(-i).
def weights(i):
    return range(-i, i+1, 2)

def fold(L, i):
    # C_i C_(L-1) as a nonnegative sum of X_L^p C_j,
    # where X_L = y^L + y^(-L) and j < L.
    out = Counter()
    for h in range(L-1-i, L+i, 2):
        if h < L:
            out[h,0] += 1
        else:
            out[h-L,1] += 1
            out[2*L-2-h,0] += 1
    lhs = Counter(a+b for a in weights(i) for b in weights(L-1))
    rhs = Counter()
    for (j,p),m in out.items():
        for e in weights(j):
            for shift in ((0,) if p == 0 else (-L,L)):
                rhs[e+shift] += m
    assert lhs == rhs
    return out

def certificate(D,g,w,ell):
    L = tuple(D//wi for wi in w)
    fold_table = {(l,i):fold(l,i) for l in set(L) for i in range(l)}
    base = {}
    stats = Counter()
    overlap = []
    bad = []
    for I in product(*(range(l) for l in L)):
        for v in (0,g):
            A = Counter(sum(wi*ei for wi,ei in zip(w,e))
                        for e in product(*(weights(i) for i in I))
                        if (sum(li*ei for li,ei in zip(ell,e))-v) % (2*g) == 0)
            assert all(A[k] == A[-k] for k in A)
            assert max(map(abs,A),default=0) < 3*D
            for q in (0,D):
                # Project to exponent q mod 2D, then express in
                # X = x^D + x^(-D), using x^(2D)+x^(-2D)=X^2-2.
                poly = (A[0]-2*A[2*D], 0, A[2*D]) if q==0 else (0,A[D],0)
                base[I,q,v] = poly
                stats['states'] += 1
                stats['nonzero states'] += any(poly)
                if q==0 and A[2*D]:
                    overlap.append((A[0]-2*A[2*D],I,v,A[0],A[2*D]))
                if min(poly)<0:
                    bad.append((I,q,v,poly))
    print("D,g", D,g, "fold identities",len(fold_table),
          "base states",dict(stats),"negative states",bad[:10],
          "states with A(2D)>0",len(overlap),
          "minimum slack and witness",min(overlap,default=None),
          "slack histogram",sorted(Counter(row[0] for row in overlap).items()))

    def block(l,n):
        cur = Counter({(0,0):1})
        for _ in range(n):
            nxt = Counter()
            for (i,k),m in cur.items():
                for (j,p),b in fold_table[l,i].items():
                    nxt[j,k+p] += m*b
            cur = nxt
        return cur

    for ns in ((1,1,1),(2,2,2),(4,4,4),(1,1,10),(1,1,5),(5,5,11),(7,10,13)):
        W = sum(x*y for x,y in zip(w,ns))
        if W%D or sum(x*y for x,y in zip(ell,ns))%g:
            continue
        s = sum(ns)-W//D
        out = Counter()
        for terms in product(*(block(l,n).items() for l,n in zip(L,ns))):
            I = tuple(t[0][0] for t in terms)
            K = tuple(t[0][1] for t in terms)
            coeff = terms[0][1]*terms[1][1]*terms[2][1]
            q = (-D*(s+sum(K))) % (2*D)
            v = -sum(li*((l-1)*n+l*k) for li,l,n,k in zip(ell,L,ns,K)) % (2*g)
            for p,b in enumerate(base[I,q,v]):
                if b:
                    out[sum(K)+p] += coeff*b
        assert all(0<=k<=s and (k-s)%2==0 for k in out)
        gamma = [out[s-2*j] for j in range(s//2+1)]
        # Independent direct digit enumeration by convolution.
        raw = Counter({(0,0):1})
        for l,wi,li,n in zip(L,w,ell,ns):
            for _ in range(n):
                nxt = Counter()
                for (z,u),val in raw.items():
                    for j in range(l):
                        nxt[z+wi*j,(u+li*j)%g] += val
                raw = nxt
        for h in range(s+1):
            assert raw[h*D,0] == sum(m*comb(s-2*j,h-j)
                                     for j,m in enumerate(gamma) if j<=h<=s-j)
        print("checked",ns,"s",s,"gamma",gamma)

certificate(6,3,(1,1,1),(0,1,2))
certificate(4,2,(1,1,2),(1,0,1))
```
