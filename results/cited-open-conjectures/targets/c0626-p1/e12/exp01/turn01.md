```python
from itertools import product, combinations
from collections import Counter, defaultdict
from math import comb, factorial
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Normalize the doubles to e_1,...,e_7. A direction is represented once
# up to sign. Relabel its three cosets so the double counts are decreasing.
types = Counter()
for h in product(range(3), repeat=7):
    if next((x for x in h if x), 0) == 1:
        types[tuple(sorted(Counter({i:h.count(i) for i in range(3)}).values(),
                           reverse=True))] += 1
assert sum(types.values()) == 1093 and types[(7,0,0)] == 1
lam = (7,0,0)
ks = sorted(set(types) - {lam})
C = comb(18,9)

@lru_cache(None)
def balanced_scalar(r):
    target = 2 * (r[1]+2*r[2]) % 3
    return sum(comb(r[0],9-j-k)*comb(r[1],j)*comb(r[2],k)
               for j in range(min(9,r[1])+1)
               for k in range(min(9-j,r[2])+1)
               if 0 <= 9-j-k <= r[0] and (j+2*k)%3 == target)

def matching_weight(d):
    odd = [i for i in range(3) if d[i]%2]
    if len(odd) != 1:
        return 0,None
    u = odd[0]
    m = d[u]
    for i,n in enumerate(d):
        t = n-int(i==u)
        m *= factorial(t)//(2**(t//2)*factorial(t//2))
    return m,u

def objective(d,w):
    m,u = matching_weight(d)
    if not m:
        return 0
    return m * balanced_scalar(tuple(w[i]+2*int(i==u) for i in range(3)))

def moments(d,w):
    # Per hyperplane direction: counts of monochromatic subsets of types
    # WW, WWW, DW, DDW and DWW. Every support triple is affinely independent.
    return (sum(comb(n,2) for n in w), sum(comb(n,3) for n in w),
            sum(a*b for a,b in zip(d,w)),
            sum(comb(a,2)*b for a,b in zip(d,w)),
            sum(a*comb(b,2) for a,b in zip(d,w)))

totals = (364*comb(16,2),121*comb(16,3),364*7*16,
          121*comb(7,2)*16,121*7*comb(16,2))
assert sum(types[d]*matching_weight(d)[0] for d in types)==105*40
excluded = {(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles = [(c,a,16-c-a) for c in range(17) for a in range(17-c)
            if a>=16-c-a and (a-(16-c-a))%3==0 and c<16
            and (c,a,16-c-a) not in excluded]
assert len(profiles)==23

# Before integral search, compute a certified concentration requirement.
# For each profile and L, assume every nonconstant-on-doubles direction
# has at most L singletons in any coset. Minimize the sum of all 105*40
# scalar counts, sharing one direction histogram across its matchings.
# Floating-point LP only proposes multipliers; integer arithmetic alone
# decides whether this lower bound rules out simultaneous vanishing.
threshold = 105*13*C
scale = 10**6
certs = defaultdict(list)
for L in range(8,17):
    groups = []
    E = []
    costs = []
    for t,d in enumerate(ks):
        group = []
        for x in range(L+1):
            for y in range(L+1):
                w = x,y,16-x-y
                if not 0<=w[2]<=L or (w[1]+2*w[2]-d[1]-2*d[2])%3:
                    continue
                m = moments(d,w)
                cost = objective(d,w)
                group.append((m,cost))
                E.append([int(i==t) for i in range(len(ks))]+list(m))
                costs.append(cost)
        assert group
        groups.append(group)
    A = np.array(E,dtype=float).T
    for p in profiles:
        rhs = tuple(x-y for x,y in zip(totals,moments(lam,p)))
        result = linprog(costs,A_eq=A,b_eq=[types[d] for d in ks]+list(rhs),
                         bounds=(0,None),method="highs")
        if not result.success:
            continue  # never count an uncertified infeasibility
        v = tuple(round(scale*float(z)) for z in result.eqlin.marginals[-5:])
        dot = lambda a,b: sum(i*j for i,j in zip(a,b))
        num = scale*objective(lam,p)+dot(v,rhs)
        for d,group in zip(ks,groups):
            num += types[d]*min(scale*cost-dot(v,m) for m,cost in group)
        if num > scale*threshold:
            # Integer lower bound on the sum of balanced nine-subset counts.
            certs[p].append((L,(num-scale*threshold+27*scale-1)//(27*scale)))
print("type: (number of directions, compatible matchings per direction)")
print({d:(types[d],matching_weight(d)[0]) for d in sorted(types)})
print("profile: (largest excluded nonconstant coset cap L, certified lower bound)")
for p in profiles:
    print(p, max(certs[p],default=None))
```
