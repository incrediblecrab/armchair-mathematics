```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from fractions import Fraction
from math import comb

T = ((0,2),(2,4),(4,6),(0,6),(0,4),(6,8))
z = (2,6)
O = (0,)*6
E = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))
d = (1,-1,1,-1,0,0)
v = (0,1,0,1,-1,0)
tilts = ((1,4),(1,2),(1,1),(2,1),(4,1))

def cross(ab, cd):
    a,b = ab
    c,d = cd
    return a < c < b < d or c < a < d < b

def mul(P,Q):
    R = Counter()
    for a,h in P.items():
        for b,k in Q.items():
            R[tuple(x+y for x,y in zip(a,b))] += h*k
    return R

def arc(a,b):
    return var(*sorted((a,b)))

@cache
def var(a,b):
    if b == a+1 or (a,b) == (0,8):
        return Counter({O:1})
    if (a,b) in T:
        return Counter({E[T.index((a,b))]:1})
    i = next(i for i,s in enumerate(T) if cross((a,b),s))
    u,w = T[i]
    P = mul(arc(a,u),arc(b,w)) + mul(arc(a,w),arc(b,u))
    return Counter({tuple(x-y for x,y in zip(e,E[i])):h for e,h in P.items()})

assert var(*z) == Counter({v:1,tuple(x+y for x,y in zip(v,d)):1})
for a,b,c,f in combinations(range(9),4):
    assert mul(arc(a,c),arc(b,f)) == mul(arc(a,b),arc(c,f)) + mul(arc(a,f),arc(b,c))

diags = [ab for ab in combinations(range(9),2) if 1 < ab[1]-ab[0] < 8]
eligible = [ab for ab in diags if not cross(ab,z)]
stats = Counter()
worst = {}
midpoint_example = None
slab_example = None

def exact_witness(N,P,j,beta,q,row,p,s):
    L = 1
    while True:
        r,m = (p+s)*L,p*L
        exps = [tuple(r*v[i]+m*d[i]+beta[i]+h*E[j][i] for i in range(6))
                for h in (q-1,q,q+1)]
        vals = [sum(c*comb(r,m-l) for l,c in row.get(h,{}).items() if 0 <= m-l <= r)
                for h in (q-1,q,q+1)]
        if vals[1]**2 < vals[0]*vals[2]:
            # Independent extraction from the ungrouped Laurent polynomial N.
            for e,value in zip(exps,vals):
                direct = 0
                for a,c in P.items():
                    k = e[0]-r*v[0]-a[0]
                    if 0 <= k <= r and all(e[i] == r*v[i]+k*d[i]+a[i] for i in range(6)):
                        direct += c*comb(r,k)
                assert direct == value
            S = list(dict.fromkeys((z,)+N))
            for ab in diags:
                if ab not in S and all(not cross(ab,cd) for cd in S):
                    S.append(ab)
            assert len(S) == 6
            print("FINITE WITNESS", dict(T=T,N=N,r=r,containing_seed=S,tilt=(p,s),
                  m=m,j=j+1,exponents=exps,coefficients=vals,
                  minor=vals[1]**2-vals[0]*vals[2]))
            return
        L *= 2

for size in (2,3):
    for N in combinations(eligible,size):
        if any(cross(a,b) for a,b in combinations(N,2)):
            continue
        stats["products",size,"includes_z" if z in N else "excludes_z"] += 1
        P = Counter({O:1})
        for ab in N:
            P = mul(P,var(*ab))
        for j in range(6):
            k = 1 if j == 0 else 0
            groups = defaultdict(lambda: defaultdict(Counter))
            for a,c in P.items():
                l = a[k]*d[k]
                q = a[j]-l*d[j]
                beta = tuple(a[i]-l*d[i]-q*E[j][i] for i in range(6))
                assert beta[k] == beta[j] == 0
                groups[beta][q][l] += c
            for beta,row in groups.items():
                stats["cosets"] += 1
                lo = min(min(A) for A in row.values())
                hi = max(max(A) for A in row.values())
                qlo,qhi = min(row),max(row)
                for p,s in tilts:
                    # Clear the same positive factor from every comparison in this slice.
                    weights = {l:p**(l-lo)*s**(hi-l) for l in range(lo,hi+1)}
                    H = {q:sum(c*weights[l] for l,c in A.items()) for q,A in row.items()}
                    vals = [H.get(q,0) for q in range(qlo,qhi+1)]
                    peak = vals.index(max(vals))
                    stats["tilted_slices"] += 1
                    stats["nonunimodal"] += int(vals[:peak+1] != sorted(vals[:peak+1])
                                                or vals[peak:] != sorted(vals[peak:],reverse=True))
                    for q in range(qlo+1,qhi):
                        a,b,c = (H.get(h,0) for h in (q-1,q,q+1))
                        if not a*c:
                            continue
                        stats["positive_neighbor_tests"] += 1
                        stats["equalities"] += int(b*b == a*c)
                        if b*b < a*c:
                            exact_witness(N,P,j,beta,q,row,p,s)
                            raise SystemExit
                        ratio = Fraction(b*b,a*c)
                        key = (p,s)
                        if key not in worst or ratio < worst[key][0]:
                            scale = Fraction(s)**hi / Fraction(p)**lo
                            worst[key] = (ratio,N,j+1,beta,q,
                                          tuple(Fraction(h)/scale for h in (a,b,c)),
                                          tuple(dict(row[h]) for h in (q-1,q,q+1)))
                # Can the same tables rule out finite-power failures for every r?
                # Multiplication by binom(r,m-l) preserves this midpoint inequality.
                for q in range(qlo+1,qhi):
                    B = row.get(q,{})
                    for u,a in row.get(q-1,{}).items():
                        for w,c in row.get(q+1,{}).items():
                            stats["midpoint_tests"] += 1
                            h = (u+w)//2
                            prod = B.get(h,0)*B.get(u+w-h,0)
                            if prod < a*c:
                                stats["midpoint_failures"] += 1
                                if midpoint_example is None:
                                    midpoint_example = (N,j+1,beta,q,u,w,prod,a*c)
                # The finite binomial weights select precisely an integer slab in l.
                for A in range(lo,hi+1):
                    for B in range(A,hi+1):
                        qs = [q for q,C in row.items() if any(A <= l <= B for l in C)]
                        if qs:
                            stats["nonempty_slab_tests"] += 1
                            if max(qs)-min(qs)+1 != len(qs):
                                stats["slab_gaps"] += 1
                                if slab_example is None:
                                    slab_example = (N,j+1,beta,A,B,sorted(qs))

print("eligible including z:",eligible)
print("totals:",dict(stats))
for tilt,record in worst.items():
    print("minimum ratio, N, direction (1-based), beta, q, actual H triple, l tables:",
          tilt,record)
print("first midpoint failure:",midpoint_example,"first slab gap:",slab_example)
```
