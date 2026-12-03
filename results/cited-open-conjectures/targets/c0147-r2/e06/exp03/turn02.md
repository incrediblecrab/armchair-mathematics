```python
# A zero moment triple leaves one possibility worth checking: if F(1)=0
# but F is nonzero, it must have a negative coefficient. Resolve these
# boundary cases using the q=0 Gram recurrence on the same four systems.
from functools import cache
from itertools import accumulate
from collections import Counter
from math import factorial, prod
import numpy as np

n = 18
sources = [(6,4,4,3,1), (6,5,3,2,2)]
expected = {
    (sources[0],2): (164,73), (sources[0],3): (164,16),
    (sources[1],2): (168,59), (sources[1],3): (168,9),
}

def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s,cap),0,-1):
        for t in partitions(s-a,a):
            yield (a,)+t

parts = sorted(partitions(n,n))
N = factorial(n)
cs = np.array([N//prod(r**m*factorial(m) for r,m in Counter(p).items())
               for p in parts], dtype=object)
prefix = {p: tuple(accumulate(p+(0,)*(n-len(p)))) for p in parts}

@cache
def strips(l,r):
    L = len(l)
    beads = tuple(x+L-i-1 for i,x in enumerate(l))
    out = []
    for i,b in enumerate(beads):
        t = b-r
        if t < 0 or t in beads:
            continue
        moved = sorted(beads[:i]+beads[i+1:]+(t,), reverse=True)
        s = tuple(x-L+j+1 for j,x in enumerate(moved))
        out.append((tuple(x for x in s if x), (-1)**sum(t<x<b for x in beads)))
    return out

@cache
def chi(l,p):
    if not p:
        return int(not l)
    return sum(sign*chi(s,p[1:]) for s,sign in strips(l,p[0]))

def weights(p,k,D):
    # Coefficients of prod_r (1-q^r)/(1-q^(kr)).
    w = [1]+[0]*D
    for r in p:
        for i in range(D,r-1,-1):
            w[i] -= w[i-r]
        for i in range(k*r,D+1):
            w[i] += w[i-k*r]
    return w

for mu in sources:
    labels = [p for p in parts if all(x<=y for x,y in zip(prefix[p],prefix[mu]))]
    assert labels[-1] == mu
    X = np.array([[chi(l,p) for p in parts] for l in labels], dtype=object)
    assert np.array_equal((X*cs)@X.T, N*np.eye(len(labels),dtype=object))
    for k in (2,3):
        h = [a-j + k*(1+sum(b>=j for b in mu[i+1:]))
             for i,a in enumerate(mu) for j in range(1,a+1)]
        G = [1]
        for a in h:
            new = [0]*(len(G)+a-1)
            for i,g in enumerate(G):
                for j in range(a):
                    new[i+j] += g
            G = new
        D = len(G)-1
        W = np.array([weights(p,k,D) for p in parts], dtype=object)
        F = np.zeros((len(labels),D+1),dtype=object)
        B = np.zeros((len(parts),D+1),dtype=object)
        for d in range(D+1):
            # B[r,j] = sum_l chi^l(r) [q^j]F_l. The order-zero Gram
            # matrix is the identity, so all unknowns at d are isolated.
            if d:
                tail = (W[:,1:d+1]*B[:,d-1::-1]).sum(axis=1)
                rhs = -(X[:-1]@(cs*tail))
                assert all(x%N == 0 for x in rhs)
                F[:-1,d] = rhs//N
            F[-1,d] = G[d]
            B[:,d] = X.T@F[:,d]
        assert np.array_equal(F,F[:,::-1])
        stats = Counter()
        negative = []
        zero_mass_nonzero = []
        for l,row in zip(labels,F.tolist()):
            if len(l)<2 or l[1]==1:
                continue
            stats["targets"] += 1
            stats["coefficient_slots"] += D+1
            a = sum(row)
            b = sum(c*(2*i-D)**2 for i,c in enumerate(row))
            e = sum(c*(2*i-D)**4 for i,c in enumerate(row))
            if a==b==e==0:
                stats["zero_moment_triples"] += 1
            support = [i for i,c in enumerate(row) if c]
            if not support:
                stats["identically_zero"] += 1
                continue
            if a==0:
                zero_mass_nonzero.append(l)
            stats["nonzero"] += 1
            stats["positive_entries"] += sum(c>0 for c in row)
            stats["negative_entries"] += sum(c<0 for c in row)
            stats["gapped_supports"] += (len(support)!=support[-1]-support[0]+1)
            if min(row)<0:
                i = next(i for i,c in enumerate(row) if c<0)
                negative.append((mu,l,k,i,row[i]))
        assert (stats["targets"],stats["zero_moment_triples"]) == expected[mu,k]
        sample = (5,4,4,3,2)
        row = F[labels.index(sample)].tolist()
        supp = [i for i,c in enumerate(row) if c]
        print(mu,k,"D",D,dict(stats),"zero-mass but nonzero",zero_mass_nonzero,
              "negative certificates",negative[:3],flush=True)
        print("sample",sample,"support endpoints",supp[0],supp[-1],
              "first coefficient",row[supp[0]],"central coefficient",row[D//2],
              "mass",sum(row),flush=True)
```
