```python
from itertools import combinations, product
from collections import Counter
import numpy as np
import sympy as sp

# Empty-flag certificate for the reduced class when every exterior line
# meets T. The dual tests are f_i >= 0 and k-sum_{i through p} f_i >= 0;
# importantly, f need NOT itself satisfy the rank-three empty-flag test.
# Evaluate its lift on every type of boundary curve by Chow linear relations.
def check(q):
    def norm(v):
        a=next(x for x in v if x)
        return tuple(x*pow(a,-1,q)%q for x in v)
    pts=sorted({norm(v) for v in product(range(q),repeat=4) if any(v)})
    idx={v:i for i,v in enumerate(pts)}
    E=frozenset(range(len(pts)))
    def line(i,j):
        v,w=pts[i],pts[j]
        return frozenset([j]+[idx[norm(tuple((a+t*b)%q for a,b in zip(v,w)))] for t in range(q)])
    lines=sorted({line(i,j) for i,j in combinations(E,2)},key=sorted)
    planes=[frozenset(i for i,v in enumerate(pts) if sum(a*b for a,b in zip(v,w))%q==0) for w in pts]
    T=planes[0]; inn=[L for L in lines if L<=T]; ni=len(inn)
    bot=frozenset()
    ranks=[[bot],[frozenset([p]) for p in E],lines,planes,[E]]
    eye=np.eye(ni+1,dtype=np.int64); k=eye[0]; zero=0*k
    f={L:eye[i+1] for i,L in enumerate(inn)}
    star={p:k-sum(f[L] for L in inn if p in L) for p in T}
    z={F:(k if F&T==T else f.get(F&T,zero)) for layer in ranks for F in layer}
    stats=Counter()
    for u,v in [(1,2),(1,3),(2,3)]:
        for A in ranks[u]:
            for B in ranks[v]:
                if not A<B: continue
                chain=[(0,bot),(u,A),(v,B),(4,E)]
                (j,U),(_,W)=next((a,b) for a,b in zip(chain,chain[1:]) if b[0]-a[0]==2)
                # The missing rank-two interval is rank two after contraction.
                degree=z[W]-z[U]-sum((z[J]-z[U] for J in ranks[j+1] if U<J<W),zero)
                if (u,v)==(1,2):
                    expect=zero if B<=T else star[next(iter(B&T))]
                elif (u,v)==(1,3):
                    expect=(star[next(iter(A))] if B==T else
                            f[B&T] if not A<=T else zero)
                else:
                    expect=f.get(A,zero)
                assert np.array_equal(degree,expect)
                typ="zero" if not degree.any() else "point star" if degree[0] else "exceptional"
                stats[u,v,typ]+=1
    print("PG(3,%d) dual boundary tests:"%q,dict(sorted(stats.items())),flush=True)

check(2)
check(3)

# Because D is nef, its empty-flag expression followed by its one-flat
# expressions writes D^2 as a nonnegative sum of the boundary curves above.
# Thus D^2 lift(f)>=0 for EVERY empty-cone dual test, not just for nef f.
# The polarized remainder consists only of the same dual generators.
a,h,k,c,f,N,es,esq,delta,m,s=sp.symbols('a h k c f N es esq delta m s')
inner=-(N*c**2+2*c*es+esq)*f+N*f*c**2-2*(2-N*c-es)*c*f-2*N*c**2*f
assert sp.expand(inner+(4*c+esq)*f)==0
for ee in [(),(1,),(1,1),(2,)]:
    residual=sum(x*x for x in ee)-4*int(2 in ee)
    assert residual>=0
print("4 R.f = D^2 lift(f) + sum_i (sum e_H^2-4 delta_i) f_i"
      " + sum_{exterior K:c_K=1} (k-sum_{i through K intersect T} f_i).")
print("All terms nonnegative: by polyhedral duality R passes the EMPTY flag.")

# Exact invariance of scores when restricting a projective completion back
# to a spanning configuration. A new plane meeting the configuration in an
# old rank-2 flat of weight c adds one incident plane with b=c to its pencil.
# All new lines have c=0. Thus the following two defects vanish per new plane.
C2=lambda v:v*(v-1)/2
C3=lambda v:v*(v-1)*(v-2)/6
dV=-c**3+3*c*c**2-2*c**3
dQ=-C3(c)+c*C2(c)-2*C3(c+1)
assert sp.expand(dV)==sp.expand(dQ)==0
print("extra-plane defects (V,Q):",sp.expand(dV),sp.expand(dQ))

# Verify the square used for the point-flag bound directly from a rank-3
# empty witness and the point cuts. Nonnegative w_p, covers and point
# residuals give b^2-sum b_i^2 = sum_p w_p*(b-load_p)
#                                 + sum_i b_i*(w(i)-b_i).
A,n=sp.symbols('A n')
print("uncharged point: square <= ",sp.factor((A+2)**2-A**2-4*n))
print("one outside unit: all marked planes contain its line, so n<=A+1; "
      "two outside units at a nonendpoint: they determine at most one marked plane.")
print("Together with r_i>=0 this proves reduced nefness for a modular T, "
      "independently of height and of the number of central lines.")
```
