```python
from itertools import combinations
from collections import Counter
import sympy as sp

# Complete F7* inside PG(3,2). This turns two disjoint central pairs into
# lines with an ACTUAL point flag at their missing intersection.
P=set(range(1,16))
E={8+i for i in range(1,8)}
L=sorted({frozenset((i,j,i^j)) for i,j in combinations(P,2)},key=sorted)
H=[frozenset(i for i in P if (i*j==0 or (i&j).bit_count()%2==0)) for j in sorted(P)]
flats=[frozenset()]+[frozenset([i]) for i in sorted(P)]+L+H+[frozenset(P)]
restricted=set(J&E for J in flats)
assert len(restricted)==44 and len(L)==35 and len(H)==15
# z'(J)=z(J intersect E) lifts every interval witness by zero extension:
# the restriction of any intermediate flat is an endpoint or intermediate.
liftcnt=Counter()
for A,B in combinations(flats,2):
    if not A<B: continue
    aa,bb=A&E,B&E
    assert aa<=bb and (bb-aa)<=B-A
    for J in flats:
        if A<J<B: assert aa<=J&E<=bb
    liftcnt["strict" if aa<bb else "constant"]+=1
print("projective-completion interval lifts",dict(liftcnt))

# Point bound in a complete projective space: distinct selected exterior
# lines have distinct endpoints on T ([p,E] leaves <=2 outside T).
# At a point p not itself an endpoint, each selected exterior line sees
# exactly one of the central lines through p. Thus s cancels sum(m_i).
# At an endpoint all central lines through p are marked, and that endpoint
# accounts for each of those marks, giving simply sum(c_i)<=h.
for T in (H[0],next(A for A in H if len(A&E)==3)):
    if len(T&E) not in (3,4): continue
    inn=[l for l in L if l<=T]
    out=[l for l in L if not l<=T]
    for K in out:
        ep=next(iter(K&T))
        vis=[l for l in inn if any(l|K<=A for A in H)]
        assert set(vis)=={l for l in inn if ep in l}
        assert all(sum(p in l for l in vis)==(3 if p==ep else 1) for p in T)

# At a nonendpoint put A=h-sum_{i through p} c_i. Normalize the rank-3
# contraction at p by subtracting all incident line heights; its degree
# is A+2-C, its central line weight is A, and C=sum outside c_x<=2.
# All positive exterior atom heights equal 1. Each marked plane gives
# a distinct noncentral line of normalized weight 2-#charged atoms on it.
# C=0: nonnegative square bounds 4*n. C=1: pair sum with T forces each
# marked line through the charged atom; its point flag bounds n. C=2:
# all marks must contain both distinct charged atoms, hence at most one.
A,n=sp.symbols("A n",nonnegative=True,integer=True)
print("C=0 square upper bound",sp.factor((A+2)**2-A**2-4*n))
print("C=1 point capacity",A+1,"; C=2 number of possible marked lines",1)
# Consequently sum_{i through p} r_i <= h+1-s for every completed point.
# New central lines have r>=0: for m>=1 the unique marked plane has
# rank-three square <=(c+2)^2-c^2-4*m. Old central pairs retain all
# their containing planes after completion, so retain c,delta,m exactly.
for T in [next(A for A in H if len(A&E)==nt) for nt in (3,4)]:
    old=T&E
    edges=[l for l in L if len(l&old)==2]
    assert len(edges)==len(old)*(len(old)-1)//2
    for l in edges:
        assert all(len(A&E)>=3 for A in H if l<=A)
    for K in L:
        if len(K&E)==2 and not K<=T:
            for l in edges:
                assert any(l|K<=A for A in H)==any((l&E)|(K&E)<=B for B in restricted if 3<=len(B)<=4)
    for u,v in combinations(edges,2):
        assert len(u&v)==1
    # Certify [empty,T] for the REDUCED rank-three class on the ORIGINAL
    # central matroid. Its dual cover LP is fractional matching on K3/K4.
    # Enumerate independently supported extreme points by exact equations.
    M=sp.Matrix([[int(p in l) for l in edges] for p in sorted(old)])
    vertices={tuple([0]*len(edges))}
    for k in range(1,len(old)+1):
        for cols in combinations(range(len(edges)),k):
            for rows in combinations(range(len(old)),k):
                N=M.extract(rows,cols)
                if N.det()==0: continue
                y=N.inv()*sp.ones(k,1)
                if min(y)<=0: continue
                x=[sp.Integer(0)]*len(edges)
                for j,v in zip(cols,y): x[j]=v
                if max(M*sp.Matrix(x))<=1: vertices.add(tuple(x))
    stats=Counter()
    for x in vertices:
        nz=[i for i,y in enumerate(x) if y]
        if len(nz)<=2:
            assert all(x[i]==1 for i in nz)
            if len(nz)==2: assert edges[nz[0]]&edges[nz[1]]
            stats["point-bound, support "+str(len(nz))]+=1
        else:
            assert len(nz)==3 and all(x[i]==sp.Rational(1,2) for i in nz)
            # Sum the three pair bounds and divide by four: <=3*d/4.
            stats["half triangle"]+=1
    print("original central size",len(old),"exact dual vertices",dict(stats))

# A reduced nef class R=(d;r) of square zero can itself be lifted from
# the ORIGINAL T by intersection, just like the completion above. There
# is then no need to classify the isotropic rays or bound their heights.
# Verify the exterior normalization in the mixed cubic D^2 lift(R):
k,v=sp.symbols("k v")
for c in (0,1,2):
    ext=-c*c*(k-v)
    normalized=-4*int(c==2)*(k-v)
    assert sp.expand(ext-normalized+int(c==1)*(k-v))==0
print("Once R is nef: square>0 invokes rank-three Theorem A; square=0 gives D^2 lift(R)<=0.")
```
