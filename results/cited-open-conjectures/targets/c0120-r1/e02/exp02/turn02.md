```python
import numpy as np
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, prod

arcs = ((1,7), (1,6), (2,6), (2,5), (2,4))
# For fan summand counts k1,...,k6, store (A,C,D,V) =
# (k1+k2, k3+k4, k4+k5, k2+k3). The omitted k5+k6 is degree-A-C.
delta = ((1,0,0,0), (1,0,0,1), (0,1,0,1),
         (0,1,1,0), (0,0,1,0), (0,0,0,0))
terms = [delta[i-1:j-1] for i,j in arcs]

def multiply(P, arc):
    w = P.shape[0]
    out = np.zeros((w+1,)*4, dtype=np.int64)
    for t in terms[arc]:
        out[tuple(slice(v,v+w) for v in t)] += P
    return out

stats = defaultdict(Counter)
best = {}
failure = None
signs = np.array([(-1)**i for i in range(13)], dtype=np.int64)

def scan(P, m):
    global failure
    n = sum(m)
    s = stats[n]
    s["products"] += 1
    mass = prod((j-i)**r for (i,j),r in zip(arcs,m))
    assert int(P.sum()) == mass and mass**2 < 2**63
    eta02, eta04, eta05, eta06 = sum(m[2:]), m[4], m[3], m[1]+m[2]
    cols = np.arange(n+1)

    for A in range(eta02+1, n+1):
        h = A-eta02
        C,D = np.nonzero(P[A].any(axis=2))
        if not len(C):
            continue
        rows = np.arange(len(C))
        raw = P[A,C,D,::-1]  # columns are actual z exponents -n,...,0
        start = (raw != 0).argmax(axis=1)
        ix = start[:,None] + cols
        H = raw[rows[:,None], np.minimum(ix,n)] * (ix <= n)
        Q = H
        for _ in range(h):
            sg = signs[:Q.shape[1]-1]
            div = np.cumsum(Q[:,:-1]*sg, axis=1)*sg
            assert np.array_equal(div[:,-1], Q[:,-1]), ("remainder",m,h)
            Q = div
        assert np.all(Q >= 0) and np.all(Q[:,0] > 0)
        back = np.zeros_like(H)
        for j in range(h+1):
            back[:,j:j+Q.shape[1]] += comb(h,j)*Q
        assert np.array_equal(back,H)

        width = Q.shape[1] - (Q[:,::-1] != 0).argmax(axis=1)
        gaps = np.count_nonzero(Q,axis=1) != width
        diff = np.diff(Q,axis=1)
        before_mode = np.arange(diff.shape[1]) < Q.argmax(axis=1)[:,None]
        nonuni = np.any(np.where(before_mode, diff<0, diff>0),axis=1)
        num = Q[:,1:-1]**2
        den = Q[:,:-2]*Q[:,2:]
        bad = num < den
        s["slices"] += len(C)
        s["max_width"] = max(s["max_width"],int(width.max()))
        s["gaps"] += int(gaps.sum())
        s["nonuni"] += int(nonuni.sum())
        s["negative"] += int(bad.sum())
        s["equal"] += int(((den>0) & (num==den)).sum())

        def witness(r):
            key = (h, eta04-int(C[r]), eta05-int(D[r]), eta06-(n-A-int(C[r])))
            lo = -n+int(start[r])
            w = int(width[r])
            return (m,key,lo,H[r,:w+h].tolist(),Q[r,:w].tolist())

        failed = gaps | nonuni | bad.any(axis=1)
        if failure is None and failed.any():
            r = int(np.flatnonzero(failed)[0])
            failure = (witness(r), (np.flatnonzero(bad[r])+1-n+start[r]).tolist())

        rr,cc = np.nonzero(den>0)
        s["triples"] += len(rr)
        if len(rr):
            old = best.get(n)
            bn,bd = old[:2] if old else (1,0)
            win = -1
            for t,(x,y) in enumerate(zip(num[rr,cc].tolist(),den[rr,cc].tolist())):
                if x*bd < bn*y:  # Python integers for the ratio cross-products
                    bn,bd,win = x,y,t
            if win >= 0:
                r = rr[win]
                best[n] = (bn,bd,witness(r),int(-n+start[r]+cc[win]+1))

def visit(P,m,first):
    scan(P,m)
    if sum(m) < 12:
        for i in range(first,5):
            u = list(m)
            u[i] += 1
            visit(multiply(P,i),tuple(u),i)

P = np.ones((1,)*4,dtype=np.int64)
for i in range(5):
    P = multiply(P,i)
visit(P,(1,1,1,1,1),0)

fields = ("products","slices","triples","equal","negative","gaps","nonuni")
print("degree",*fields,"max_width","min_R")
for n,s in sorted(stats.items()):
    assert s["products"] == comb(n-1,4)
    print(n,*(s[k] for k in fields),s["max_width"],
          Fraction(*best[n][:2]) if n in best else "-")
print("totals",*(sum(s[k] for s in stats.values()) for k in fields))
print("first failure",failure)
if best:
    x,y,w,q = min(best.values(), key=lambda b: Fraction(*b[:2]))
    print("minimum R, center q:",Fraction(x,y),q)
    print("powers (17,16,26,25,24); exponents (13,04,05,06); lowest q; shifted H; shifted Q:")
    print(w)
```
