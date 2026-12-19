```python
from itertools import combinations
from collections import Counter
import sympy as sp

# Eliminate the remaining virtual-pair test uniformly whenever the two
# disjoint central lines i,j COVER T. In particular this covers every
# nonsingleton virtual label on any simple matroid with |T|<=4.
#
# Crossing selected lines see exactly one of i,j, so cancel from the
# desired bound. Let n count the selected lines disjoint from T, v their
# total number of incidences with i,j, C=c_i+c_j and M=delta_i+delta_j.
# The desired integral slack is h+1+v-n-C-M.
h,n,v,C,M,beta,e=sp.symbols('h n v C M beta e')
target=h+1+v-n-C-M
# n>0: an empty-flag witness has exactly 2 units outside T, supported
# on the common intersection of all n disjoint selected lines. Choose
# a random q from this mass divided by 2. Let beta_q count which of the
# two marked planes contain q, and e_q be the sum of the increments of
# q join i and q join j. Write beta,e for the respective expectations.
# Empty flag: disjoint i,j must cover the unpaid portions of both marks.
empty=h-C-2*(M-beta)
# In the normalized rank-three contraction at q, the two distinct
# planes q join i, q join j have weights summing to at most the degree
# (point test if they intersect in an atom, empty test otherwise).
# Each selected disjoint line contributes exactly 2*(visibility-1).
# At most ONE other line can appear twice: their common line, necessarily
# disjoint from T. If not selected, it contributes at most one unit.
point=h+2+2*(v-n)+1-C-e
marks=e-2*beta
assert sp.expand(empty+point+marks-(2*target+1))==0
print("exact averaging certificate: empty slack + mean contraction-pair slack"
      " (with unit allowance) + mean mark slack = 2*(d-r_i-r_j)+1.")
print("Nonnegativity and integrality give d-r_i-r_j >= 0, even with an inactive virtual line.")

# Independently verify all incidence coefficients in the contraction
# bound, for ALL choices of selected disjoint lines through q. Pair
# weights elsewhere are left independent; only their ranges 0..1 or
# 0..2 matter in certifying the worst possible residual.
def test(name,E,L,H,Ts):
    pen={K:[A for A in H if K<=A] for K in L}
    stat=Counter()
    for T in Ts:
        I=[K for K in L if K<=T]
        O=[K for K in L if not K<=T]
        def sees(K,i): return any(i<=A for A in pen[K])
        virtual={tuple(i for i in I if sees(K,i)) for K in O if not K&T}
        for U in virtual:
            assert all(not x&y for x,y in combinations(U,2))
            if len(T)<=4: assert len(U)<=2
        for i,j in combinations(I,2):
            if i&j or i|j!=T: continue
            assert all(sees(K,i)+sees(K,j)==1 for K in O if K&T)
            stat['covered pairs']+=1
            for q in E-T:
                Hi,=[A for A in pen[i] if q in A]
                Hj,=[A for A in pen[j] if q in A]
                assert Hi!=Hj and Hi&T==i and Hj&T==j
                pencil=[K for K in O if q in K]
                coeff={K:int(K<=Hi)+int(K<=Hj)-1 for K in pencil}
                dis=[K for K in pencil if not K&T]
                for K in dis:
                    assert coeff[K]==sees(K,i)+sees(K,j)-1
                for m in range(1,len(dis)+1):
                    for U in combinations(dis,m):
                        selected=set(U)
                        vv=sum(sees(K,i)+sees(K,j) for K in U)
                        # Upper bound coefficientwise even with completely
                        # arbitrary choices of crossing weight-two lines.
                        high=sum(2*coeff[K] if K in selected else
                                 (2 if K&T else 1)*max(coeff[K],0) for K in pencil)
                        residue=high-2*(vv-m)
                        assert residue in (0,1)
                        stat['residual '+str(residue)]+=1
            # n=0: only C=h,M=2 could fail. The two marked planes then
            # sum to h+4=a+2. Their intersection is disjoint from T;
            # the empty/point/common-line pencil test requires a common
            # line of weight >=2, which contradicts n=0.
            for A in pen[i]:
                for B in pen[j]:
                    if T in (A,B): continue
                    assert not (A&B&T)
                    if len(A&B)>1: assert A&B in O
    print(name,dict(sorted(stat.items())),flush=True)

E=frozenset(range(1,8))
L=list(map(frozenset,combinations(sorted(E),2)))
tri=sorted({frozenset((i,j,i^j)) for i,j in L},key=sorted)
H=tri+[E-u for u in tri]
test("F7*, every center",E,L,H,H)
E=frozenset(range(8))
L=list(map(frozenset,combinations(sorted(E),2)))
leg=[frozenset((2*i,2*i+1)) for i in range(4)]
ch=[leg[i]|leg[j] for i,j in combinations(range(4),2) if (i,j)!=(2,3)]
H=ch+[frozenset(t) for t in combinations(sorted(E),3) if not any(set(t)<=J for J in ch)]
test("Vamos, every center",E,L,H,H)

# A nonpaving restriction, also with a six-point plane covered by two
# three-point lines. Build flats by actual vector spans over F_3.
from itertools import product
def norm(x):
    u=next(a for a in x if a)
    return tuple(a*pow(u,-1,3)%3 for a in x)
Tvec=[(1,0,t,0) for t in range(3)]+[(0,1,t,0) for t in range(3)]
vec=Tvec+[(x,y,(x*y)%3,1) for x,y in product(range(3),repeat=2)]
E=frozenset(range(len(vec)))
def rank(J):
    rows=[list(vec[i]) for i in J]
    r=0
    for j in range(4):
        k=next((k for k in range(r,len(rows)) if rows[k][j]%3),None)
        if k is None: continue
        rows[r],rows[k]=rows[k],rows[r]
        u=pow(rows[r][j]%3,-1,3)
        rows[r]=[a*u%3 for a in rows[r]]
        for k in range(r+1,len(rows)):
            w=rows[k][j]
            rows[k]=[(a-w*b)%3 for a,b in zip(rows[k],rows[r])]
        r+=1
    return r
def layer(k):
    return sorted({frozenset(p for p in E if rank(J+(p,))==k)
                   for J in combinations(sorted(E),k) if rank(J)==k},key=sorted)
L=layer(2); H=layer(3)
T=frozenset(range(6))
assert T in H
test("F3 configuration, six-point center",E,L,H,[T])
print("Scope: the pair lemma closes all virtual-label tests for |T|<=4."
      " It does not bound a three-line virtual load, nor a noncovering pair in a larger T.")
```
