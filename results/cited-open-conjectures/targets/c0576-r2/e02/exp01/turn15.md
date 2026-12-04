```python
from itertools import combinations
from collections import Counter
import sympy as sp

# Stress-test the virtual-point step of the charge on three disjoint
# central lines. Each is visible from K, but their marked planes share
# different exterior lines in pairs. No projective completion is assumed.
E=frozenset(range(12))
T=frozenset(range(6))
I=[frozenset((2*i,2*i+1)) for i in range(3)]
K=frozenset((10,11))
p=6
X=[frozenset(s) for s in combinations((7,8,9),2)]
marks=[i|{p}|x for i,x in zip(I,X)]
special=[T]+[K|i for i in I]+marks
assert all(len(A&B)<=2 for A,B in combinations(special,2))
lines=list(map(frozenset,combinations(sorted(E),2)))
planes=special+[frozenset(J) for J in combinations(sorted(E),3)
                if not any(set(J)<=H for H in special)]
assert all(sum(set(J)<=H for H in planes)==1 for J in combinations(sorted(E),3))
flats=[frozenset()]+[frozenset((i,)) for i in sorted(E)]+lines+planes+[E]
rank={F:r for r,layer in enumerate([[flats[0]],flats[1:13],lines,planes,[E]]) for F in layer}
intervals=[(A,B,[J for J in flats if A<J<B]) for A in flats for B in flats if A<B]
# Verify geometric-lattice axioms (atomisticity is immediate here).
assert all(A&B in rank for A,B in combinations(flats,2))
for A in flats:
    for x in E-A:
        js=[B for B in flats if A|{x}<=B and rank[B]==rank[A]+1]
        assert len(js)==1
print("rank-four matroid: f-vector",dict(sorted(Counter(rank.values()).items())),
      "strict intervals",len(intervals),flush=True)

t=sp.symbols('t',integer=True,nonnegative=True)
u=2+t
a=3*u+2
z=dict.fromkeys(flats,sp.Integer(0))
z[E]=a
z[T]=3*u
for i in I: z[i]=u
for H in planes:
    if H!=T and any(i<=H for i in I): z[H]=u+2*int(H in marks)

# Produce exact integer witnesses without assuming arbitrary interval
# increments are nonnegative. Rank-two intervals have a partition of
# atoms; the remaining intervals are covered by explicit point choices.
def certificate(stage):
    f={J:int(v.subs(t,0) if stage==0 else v.coeff(t)) for J,v in z.items()}
    for A,B,mid in intervals:
        atoms=sorted(B-A)
        budget=f[B]-f[A]
        w={i:0 for i in atoms}
        if rank[B]-rank[A]==2:
            for J in mid: w[min(J-A)]=f[J]-f[A]
        elif not A and B==E:
            for i in I: w[min(i)]=f[i]
            w[p]+=2*int(stage==0)
        elif not A and B in planes:
            for i in I:
                if i<=B: w[min(i)]=f[i]
        elif len(A)==1 and B==E:
            v=next(iter(A))
            if v==p:
                if stage==0:
                    for q in (7,8,9): w[q]=2
                else:
                    for i in I: w[min(i)]=1
            else:
                for i in I: w[min(i-A)]=f[i]
                w[p]+=2*int(stage==0)
        w[atoms[0]]+=budget-sum(w.values())
        assert sum(w.values())==budget
        assert all(sum(w[v] for v in J-A)>=f[J]-f[A] for J in mid),(A,B,w,stage)
    print("verified integral witnesses:",("seed","increment")[stage],len(intervals),flush=True)
certificate(0)
certificate(1)

V=a**3-sum(z[H]**3 for H in planes)
choose2=lambda n:sp.expand(n*(n-1)/2)
choose3=lambda n:sp.expand(n*(n-1)*(n-2)/6)
Q=choose3(a-1)-sum(choose3(z[H]) for H in planes)
for L in lines:
    js=[H for H in planes if L<H]
    b=sum(z[H] for H in js); c=z[L]; n=len(js)-1
    V-=3*(a-b)*c*c+2*n*c**3
    Q+=(1-a+b)*choose2(c)-2*n*choose3(c+1)
visible=[i for i in I if any(i|K<=H for H in planes)]
assert visible==I
d=z[T]+1
r=[z[i]+1 for i in I]
assert sp.expand(choose2(d-1)-sum(map(choose2,r))-Q)==0
print("h, reduced degree, reduced weights:",z[T],d,r)
print("excess of virtual load over degree:",sp.expand(sum(r)-d))
print("V,Q:",sp.factor(V),sp.factor(Q),"seed:",V.subs(t,0),Q.subs(t,0))
print("pairwise marked-plane intersections:",[sorted(A&B) for A,B in combinations(marks,2)])
print("The three I_i must concur at K intersect T in any projective realization."
      " The three marked planes through p would then share a line;"
      " their three distinct pairwise intersections forbid this.")
```
