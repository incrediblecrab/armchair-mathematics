```python
from collections import Counter, defaultdict
from functools import cache
import numpy as np

# Independent LR-rule computation on the same family. Resolve the product
# through eta: c[A,B -> eta] * c[eta,C -> mu]. Also recover the actual
# three lattice points to distinguish a segment from a triangle.
D = 10
blocks = [(a,b,0) for a in range(1,D+1) for b in range(a+1)]

@cache
def parts(n):
    return np.array([(n-y-z,y,z) for z in range(n//3+1)
                     for y in range(z,(n-z)//2+1)], dtype=np.int64)

def dim(v):
    x,y,z = v.T
    return (x-y+1)*(y-z+1)*(x-z+2)//2

def lr(inner, b2, outer):
    # Content is (|outer|-|inner|-b2, b2). Its lattice word forces
    # row 1 to be all ones. If row 2 has k twos, row 3 has b2-k.
    # After adding the ones the shape is (x,y-k,z-b2+k). Both
    # additions must be horizontal strips; both row prefixes must ballot.
    a,b,c = inner.T[:,:,None]
    x,y,z = outer.T
    lo = np.maximum(0, np.maximum(y-a, c-z+b2))
    hi = np.minimum(np.minimum(b2,y-z), np.minimum(y-b,b-z+b2))
    hi = np.minimum(hi, np.minimum(x-a,x+y-a-b-b2))
    return lo, np.maximum(hi-lo+1, 0)

def via_lr(A,B,C,mu,M):
    E = parts(M*(sum(A)+sum(B)))
    _,r = lr(M*np.array([A]), M*B[1], E)
    _,v = lr(E, M*C[1], M*np.array([mu]))
    return int((r @ v)[0,0])

Q = (2,1,0)
print("independent quartic control", [via_lr(Q,Q,Q,(4,3,2),M) for M in range(7)], flush=True)

groups = defaultdict(list)
stats, examples = Counter(), {}
tested = 0
for k,C in enumerate(blocks):
    # Add pairs with second index k; all accumulated pairs have B <= C.
    B = C
    for A in blocks[:k+1]:
        s = sum(A)+sum(B)
        low,r = lr(np.array([A]), B[1], parts(s))
        _,r2 = lr(2*np.array([A]), 2*B[1], parts(2*s))
        groups[s].append((A,B,low[0],r[0],r2[0]))
    for s,group in groups.items():
        E,T = parts(s),parts(s+sum(C))
        low,v = lr(E,C[1],T)
        r = np.stack([g[3] for g in group])
        coeff = r @ v
        assert np.array_equal(coeff @ dim(T),
            [int(dim(np.array(A))*dim(np.array(B))*dim(np.array(C))) for A,B,*_ in group])
        tested += coeff.size
        rows,cols = np.nonzero(coeff == 3)
        if not len(rows):
            continue
        _,v2 = lr(parts(2*s),2*C[1],2*T)
        coeff2 = np.stack([g[4] for g in group]) @ v2
        for i,j in zip(rows,cols):
            A,B,first_lo,first_count,_ = group[i]
            eta_ids = np.flatnonzero((first_count > 0) & (v[:,j] > 0))
            pts = []
            for t in eta_ids:
                x,y = map(int,E[t,:2])
                k0,l0 = int(first_lo[t]),int(low[t,j])
                pts.extend((x,y,h,l) for h in range(k0,k0+int(first_count[t]))
                           for l in range(l0,l0+int(v[t,j])))
            p,q,rp = sorted(pts)
            collinear = all(a+c == 2*b for a,b,c in zip(p,q,rp))
            h2 = int(coeff2[i,j])
            key = (len(eta_ids),"collinear" if collinear else "noncollinear",h2)
            stats[key] += 1
            if key not in examples:
                mu = tuple(map(int,T[j]))
                examples[key] = (A,B,C,mu,sorted(pts),
                                 [via_lr(A,B,C,mu,M) for M in range(1,7)])
    if C[0] == C[1] and C[0] in (4,7,10):
        print("width",C[0],"tested",tested,"base-three",sum(stats.values()),
              "(intermediate shapes, geometry, c(2))",sorted(stats.items()),flush=True)
for key,example in sorted(examples.items()):
    print(key,example)
```
