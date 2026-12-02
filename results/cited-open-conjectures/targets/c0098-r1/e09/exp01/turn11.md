```python
from collections import Counter
from functools import cache
from itertools import combinations, product

p = 37
F = frozenset(range(1, p))
ts = tuple(range(1, 36))
J = 10

# For three singleton-fiber rays, a missing external direction t makes
# A, tB, -(1+t)C pairwise disjoint. The 90 remaining profiles have
# s=2 or 3 holes and require M>=11 missing directions.
#
# Complete these supports without losing any of those missing directions:
# P(x,y)=prod(1-ax)prod(1-by)prod(1+c(x+y)); let G be 1/P truncated
# through total degree s. At each missing t, G(x,tx) is precisely the
# hole polynomial, so PG=1+O(degree M) (M distinct roots per homogeneous
# coefficient of degree <M). The operator D(F)=d_x d_y((d_x-d_y)F/F)
# is additive on products and D(P)=0. Thus D(G) vanishes through degree
# M-4; its numerator over G^3 has degree <=3s-3. Since M>=3s+1, D(G)=0.
# At a factor g of multiplicity e, the order-three pole coefficient is
# 2e*g_x*g_y*(g_x-g_y), so g divides one of these three derivatives.
# As deg(g)<37, g depends only on x, y or x+y. Over the algebraic
# closure these factors are therefore linear; restriction to any missing
# t shows their nonzero coefficients are in F37. They add fixed heights
# to the three rays, giving completed sizes summing to 36.
#
# For each j=1,...,10, the completed power sums satisfy the identity
# A_j + t^j B_j + (-1-t)^j C_j = 0 (degree <=10 and >=11 roots).
# Thus A_1=B_1=C_1 and A_j=B_j=C_j=0 for 2<=j<=10. Normalize
# their common first moment by common scaling to either zero or one.
# Nine consecutive zero moments force each size >=10 by Vandermonde.
# With sizes sorted, the first two are therefore at most 12 and 13.
@cache
def supports(n, mu):
    assert 10 <= n <= 13 and mu in (0, 1)
    # Newton gives c_j=(-mu)^j/j! through j=10.
    c = [1]
    for j in range(1, J+1):
        c.append(-mu*c[-1]*pow(j, -1, p) % p)
    out = set()
    for tail in product(range(p), repeat=max(0, n-J-1)):
        coeff = c + list(tail) + ([0] if n>J else [])
        assert len(coeff) == n+1
        bins = [[] for _ in range(p)]
        for x in F:
            y = 0
            for h in coeff:
                y = (y*x+h) % p
            bins[y].append(x)
        for group in (bins if n>J else bins[:1]):
            if len(group) != n:
                continue
            S = frozenset(group)
            assert all(sum(pow(x,j,p) for x in S) % p == (mu if j==1 else 0)
                       for j in range(1,J+1))
            out.add(S)
    return tuple(sorted(out, key=lambda a:tuple(sorted(a))))

for mu in (0,1):
    for n in range(10,14):
        sets = supports(n,mu)
        print("mu",mu,"n",n,"#supports",len(sets),
              "first",sorted(sets[0]) if sets else None)

def scale(s,t):
    return frozenset(t*x % p for x in s)

def missing(A,B,C):
    out=[]
    for t in ts:
        b,c=scale(B,t),scale(C,-1-t)
        if A.isdisjoint(b) and A.isdisjoint(c) and b.isdisjoint(c):
            out.append(t)
    return tuple(out)

def from_differences(A,B,C):
    pts=[(x,0) for x in A]+[(0,y) for y in B]+[(-z%p,-z%p) for z in C]
    dirs=set()
    for (x,y),(u,v) in combinations(pts,2):
        dx,dy=(x-u)%p,(y-v)%p
        assert dx or dy
        dirs.add(dy*pow(dx,-1,p)%p if dx else p)
    return tuple(t for t in ts if -pow(t,-1,p)%p not in dirs)

triples=set()
for a in range(10,13):
    for b in range(a,(36-a)//2+1):
        c=36-a-b
        for mu in (0,1):
            for A,B in product(supports(a,mu),supports(b,mu)):
                # Any admissible completion has some missing t0, at which
                # C is forced by A and B as the scaled complement.
                for t0 in ts:
                    tB=scale(B,t0)
                    if not A.isdisjoint(tB):
                        continue
                    C=scale(F-(A|tB),pow(-1-t0,-1,p))
                    assert len(C)==c and sum(C)%p==mu
                    triples.add((A,B,C))

hist=Counter()
best=-1
for A,B,C in triples:
    m=missing(A,B,C)
    assert m==from_differences(A,B,C)
    hist[(tuple(map(len,(A,B,C))),len(m))]+=1
    if len(m)>best:
        best=len(m); witness=tuple(tuple(sorted(s)) for s in (A,B,C)),m
print("distinct completed ordered triples with a missing t:",len(triples))
print("exact histogram by sizes and missing count:",sorted(hist.items()))
print("maximum on the enumerated triples:",best,
      "attaining supports and missing t:",witness if best>=0 else None)
print("remaining singleton records requiring >=11 missing directions:",
      "all excluded" if best<11 else "not excluded by this maximum")
```
