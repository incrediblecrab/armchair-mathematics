```python
from math import comb
from fractions import Fraction
from itertools import combinations, combinations_with_replacement

# Strengthen the square budget: condition on the truth-table values at
# ANY q vertices, even ones far from x and from each other.
#
# At a zero x, expose the first satisfied term at each queried 1-vertex.
# This partitions the conditioning event into product events over terms.
# At most q selected terms can contribute one repair each. For every
# unselected term, the extra information is a list of <=q failures.
# With the two positive literals fixed these just say its d-subset D
# of blockers hits certain sets. Any allowed D can protect <=q blockers,
# one per required hit, to preserve all these failures.
#
# Put X = occupied coordinates outside the positive pair, K=|X|. Among
# allowed D with j hits in X, there are >=(d-j-q)(K-j) switches replacing
# a nonprotected blocker outside X by a fresh one in X (when d-j-q>0).
# At level j+1 at most (j+1)(N-K-d+j+1) switches point back. The lower
# bound on the consecutive count ratio is exactly the corresponding
# hypergeometric ratio for population N-q, K marked, d-q draws. Start
# at level 0 (half pair), or 1 (full pair, which MUST hit X at a zero).
# Thus P[j=0] or P[j=1 | j>=1] is bounded by the effective-population
# formula below. No independence of the various failure sets is assumed.
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def bound(N,d,q,K,start):
    if not (0<=K<=N) or K<start or N-K<d-start:
        return Fraction(0)
    D=C(N-q,d-q)
    no=C(N-q-K,d-q)
    if start==0:
        return Fraction(no,D)
    return Fraction(K*C(N-q-K,d-q-1),D-no)

# Exhaustively check the switching consequence for two arbitrary extra
# hit constraints, including overlapping ones and conditioning on J>=1.
N,d,q=7,4,2
sub=[i for i in range(1<<N) if i.bit_count()==d]
families=set()
for U,V in combinations_with_replacement(range(1,1<<N),2):
    families.add(tuple(i for i in sub if i&U and i&V))
checks=0
for K in range(N+1):
    X=(1<<K)-1
    for start in range(2):
        ub=bound(N,d,q,K,start)
        for fam in families:
            h=[(i&X).bit_count() for i in fam]
            den=sum(j>=start for j in h)
            if den:
                assert h.count(start)*ub.denominator<=den*ub.numerator
                checks+=1
print("exact conditional-hypergeometric checks",checks,flush=True)

def certificate(s,m,q):
    N=2*m-2; d=s-2
    assert 0<=q<d<=N
    worst=Fraction(0); loc=None
    for k in range(2*m+1):
        h=bound(N,d,q,k-1,0) if k>=1 else Fraction(0)
        t=bound(N,d,q,k-2,1) if k>=2 else Fraction(0)
        # Each possibly repairing selected term uses >=1 occupied bit
        # of its own disjoint pair. Every remaining half/full pair uses
        # 1/2 occupied bits respectively. Thus for r selected terms
        # with possible repairs the total expectation is <= r+(k-r)u.
        # This is increasing in r and r<=min(q,k).
        u=max(h,t/2); r=min(q,k)
        v=r+(k-r)*u
        if v>worst:
            worst=v; loc=(k,"half" if h>=t/2 else "full")
    return worst,loc

for s,m,q in [(10,101,1),(16,257,1),(32,1025,3),
              (40,1800,2),(80,7200,4),(160,28800,8),
              (64,4301,6),(100,10500,10),(128,17204,12)]:
    cost,loc=certificate(s,m,q)
    print("arbitrary queried vertices",q,"s,m",s,m,
          "certified" if cost<=s else "no certificate",
          "max upper bound",round(float(cost),6),"at",loc,flush=True)

# The arbitrary-query relaxation also composes. Expose each inner copy's
# outputs at x and at the q queried inputs to the composite. This fixes
# the (possibly distant) <=q query inputs to the independent outer function.
# Conditional on the exposed values and observed composite colors, its
# sensitive row indicators are independent of each inner copy's remaining
# randomness, so the two conditional degree bounds multiply.
```
