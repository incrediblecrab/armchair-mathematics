```python
from math import comb, prod
from fractions import Fraction

def H(a, s):
    return comb(s+a-1, a) if s else int(a == 0)

def ideals_counts(r, a, end):
    # A sublevel ideal, together with the deleted cells, is a strict partition
    # between mu and lambda. Build the zeta transform one added cell at a time.
    bottom = (r-1,) + (0,)*r
    top = (r+a-1, *range(r, 0, -1))
    states = []
    for mask in range(1 << r):
        parts = tuple(j for j in range(r, 0, -1) if mask & (1 << (j-1)))
        tail = parts + (0,)*(r-len(parts))
        for first in range(max(r-1, tail[0]+1), r+a):
            states.append((first,) + tail)
    index = {v:i for i,v in enumerate(states)}
    edges = {}
    for i, v in enumerate(states):
        for row, n in enumerate(v):
            if n <= bottom[row]:
                continue
            j = index.get(v[:row] + (n-1,) + v[row+1:])
            if j is not None:
                edges.setdefault((row,n), []).append((i,j))
    steps = [e for _,e in sorted(edges.items())]
    f = [0]*len(states)
    f[index[bottom]] = 1
    counts = [0]
    for _ in range(end):
        for step in steps:
            for dest, src in step:
                f[dest] += f[src]
        counts.append(f[index[top]])
    return counts

def stair(r,t):
    return prod(Fraction(t+i+j-2,i+j-1)
                for j in range(1,r+1) for i in range(1,j+1))

def power_coeff(values):
    layer = list(map(Fraction,values))
    d = []
    while layer:
        d.append(layer[0])
        layer = [v-u for u,v in zip(layer,layer[1:])]
    p = [d[-1]]
    for k in range(len(d)-2,-1,-1):
        p = [v/(k+1) for v in p]
        p = [d[k]-k*p[0], *(u-k*v for u,v in zip(p,p[1:])), p[-1]]
    return p

def beta_quotient(r,a,t):
    # X is the complemented northeast corner entry. Its beta-binomial law
    # collapses the two-column subtraction to a single expectation.
    masses = [comb(r+x-1,x)*comb(r+t-2-x,t-1-x) for x in range(t)]
    den = comb(2*r+t-2,t-1)
    assert sum(masses) == den
    return H(a,t) - Fraction(sum(m*(2*H(a,x)+(t+1)*H(a-1,x))
                                  for x,m in enumerate(masses)), 2*den)

def predicted_polynomial(r,a):
    # Expand the beta-binomial factorial moments in binom(t-1,k).
    # Sample including t=0 by the polynomial convention binom(-1,k)=(-1)^k.
    moments = [Fraction(1)]
    for j in range(a):
        moments.append(moments[-1]*Fraction(r+j,2*r+j))
    def eval_at(t):
        B = [Fraction(1)]
        for j in range(a):
            B.append(B[-1]*Fraction(t-1-j,j+1))
        def eh(m):
            return sum(comb(m-1,k-1)*B[k]*moments[k] for k in range(1,m+1))
        return H(a,t)-eh(a)-Fraction(t+1,2)*eh(a-1)
    return power_coeff([eval_at(t) for t in range(a+1)])

trials = [(r,a) for r in range(3,9) for a in range(3,13)]
trials += [(3,40),(6,30),(9,9),(10,5)]
checked = 0
for r,a in trials:
    n = r*(r+1)//2+a
    pol = predicted_polynomial(r,a)
    assert all(c >= 0 for c in pol)
    counts = ideals_counts(r,a,n+1)
    for t,count in enumerate(counts[1:],1):
        q = beta_quotient(r,a,t)
        assert sum(c*t**k for k,c in enumerate(pol)) == q
        assert stair(r,t)*q == count, (r,a,t)
        checked += 1
    if (r,a) in ((3,3),(4,4),(10,5)):
        print("r,a",r,a,"Omega/stair ascending power coefficients:",
              ", ".join(map(str,pol)))
print("Independent exact ideal counts matched the beta-binomial quotient:",
      checked,"nodes across",len(trials),"shapes.")

# For the proposed all-r,a positivity argument, test the ordered-composition
# inequality directly. E is expectation for b ~ Beta(r,r).
from itertools import combinations_with_replacement
from functools import lru_cache

def moment_test(r):
    @lru_cache(None)
    def moment(j):
        return Fraction(prod(range(r,r+j)),prod(range(2*r,2*r+j)))
    @lru_cache(None)
    def at(m, offset=0):
        if not m:
            return moment(offset)
        return at(m[1:],offset)-at(m[1:],offset+m[0])
    tested = 0
    for k in range(1,8):
        for m in combinations_with_replacement(range(1,7),k):
            s = m.count(1)
            deficit = 1-at(m)-(Fraction(s,2)*at(m[1:]) if s else 0)
            assert deficit >= 0
            tested += 1
    return tested
print("Exact composition inequalities checked:",
      sum(moment_test(r) for r in (3,4,8,19,100)))
```
