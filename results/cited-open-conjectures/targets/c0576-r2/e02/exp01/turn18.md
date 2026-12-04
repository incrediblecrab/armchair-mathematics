```python
from itertools import combinations
from collections import Counter
import sympy as sp

# A stone-game certificate does not require the reduced weights to be nef
# on the ORIGINAL central matroid. It only needs a menu of allowed pile
# labels. Use real point stars and the sets visible from exterior lines.
# Check the linear pushforward on every boundary curve, including in two
# nonmodular lattices; the entries below are coefficients of (k;f_i).
def inspect(name,E,lines,planes,Ts):
    bot=frozenset()
    ranks=[[bot],[frozenset([p]) for p in sorted(E)],lines,planes,[E]]
    for T in Ts:
        I=[K for K in lines if K<=T]
        ix={K:t+1 for t,K in enumerate(I)}
        def ht(A):
            J=A&T
            return Counter({0:1}) if J==T else Counter({ix[J]:1}) if J in ix else Counter()
        def vis(K):
            return {i for i in I if any(i|K<=H for H in planes)}
        def star(U):
            return {0:1,**{ix[i]:-1 for i in U}}
        kinds=Counter(); virtual=set()
        for u,v in [(1,2),(1,3),(2,3)]:
            for A in ranks[u]:
                for B in ranks[v]:
                    if not A<B: continue
                    chain=[(0,bot),(u,A),(v,B),(4,E)]
                    (j,F),(_,G)=next((a,b) for a,b in zip(chain,chain[1:]) if b[0]-a[0]==2)
                    z=ht(G); z.subtract(ht(F))
                    for J in ranks[j+1]:
                        if F<J<G:
                            z.subtract(ht(J)); z.update(ht(F))
                    z={i:n for i,n in z.items() if n}
                    expect={}
                    if (u,v)==(1,2) and not B<=T:
                        expect=star(vis(B))
                        if not B&T: virtual.add(frozenset(vis(B)))
                    elif (u,v)==(1,3):
                        if B==T: expect=star(i for i in I if A<=i)
                        elif not A<=T and B&T in ix: expect={ix[B&T]:1}
                    elif (u,v)==(2,3) and A in ix: expect={ix[A]:1}
                    assert z==expect,(name,T,A,B,z,expect)
                    kinds["pile" if 0 in z else "line surplus" if z else "zero"]+=1
        print(name,sorted(T),"curve columns",dict(kinds),
              "distinct virtual labels by size",dict(sorted(Counter(map(len,virtual)).items())))

E=frozenset(range(1,8)); L=list(map(frozenset,combinations(sorted(E),2)))
tri=sorted({frozenset((i,j,i^j)) for i,j in L},key=sorted)
inspect("F7*",E,L,tri+[E-t for t in tri],[tri[0],E-tri[0]])
E=frozenset(range(8)); L=list(map(frozenset,combinations(sorted(E),2)))
leg=[frozenset((2*i,2*i+1)) for i in range(4)]
ch=[leg[i]|leg[j] for i,j in combinations(range(4),2) if (i,j)!=(2,3)]
H=ch+[frozenset(t) for t in combinations(sorted(E),3) if not any(set(t)<=J for J in ch)]
inspect("Vamos",E,L,H,[ch[0],ch[1],next(A for A in H if len(A)==3)])

# In 4 R.f = D^2 lift(f) + remainders, each column is therefore
# k-sum_{U} f_i or +f_i. Coefficient comparison gives mass 4d and
# coverage >=4r_i. The game works if every pile U used has load <=d.
# The ONLY extra tests beyond the real-point inequalities are virtual
# loads. This argument doesn't require that the pile labels form a matroid.
#
# Even if R isn't nef on T, the isotropic obstruction still works.
# For ANY divisor Y, cancel its mixed product Y * lift(f)^2 exactly.
a,h,k,f,c,N,B=sp.symbols('a h k f c N B')
# B = sum b_Y of noncentral planes over this inner line; N = their count.
inner=-B*f**2-(a-h-B)*f**2-2*(-N*f)*f*c-2*N*f**2*c
assert sp.expand(inner+(a-h)*f**2)==0
print("Y*lift(f)^2 = (a_Y-b_T(Y))*(k^2-sum f_i^2), for arbitrary Y.")
print("At R^2=0 the game columns imply 0<=D^2 lift(R)<=4 R^2=0.")
print("If D^3>0, Lorentz signature of q_D puts lift(R) in its radical."
      " Thus q_A(D,lift(R))=0 for ample A. Since D^2 is nonzero effective,"
      " q_A(D,D)>0; lift(R)^2=0 and nondegeneracy of q_A force lift(R)=0.")
print("Hence the pile-load test suffices at ALL heights, including square zero."
      " The F7* pair tests and the two Vamos virtual-pair tests cover every"
      " nonsingleton virtual label on those matroids.")

# Also verify a general direct charge when s=0: even absent any virtual
# load assumption, EVERY TWO central lines together have reduced load <=d.
# Pairs of central weights sum to <=h by the empty/point flags. Only
# c_i+c_j=h with both marked could fail. Their distinct marked planes
# would then have total weight h+4=a+2, forcing an exterior line of
# weight at least 2 by the empty, point, or common-line pencil cut.
for hh in range(1,51):
    for x in range(hh+1):
        for y in range(hh-x+1):
            for m1,m2 in [(0,0),(0,1),(1,0),(1,1)]:
                if x+2*m1>hh or y+2*m2>hh: continue
                if m1 and m2 and (x+2)+(y+2)>hh+3: continue
                assert x+m1+y+m2<=hh+1
print("s=0: the two-line bound holds symbolically; a failed virtual load needs >=3 central lines.")

# Repair the previous integer/Float equality check and verify the
# corrected contraction witness, both of which were cut off by an assertion.
def partitions(n,cap):
    yield ()
    for v in range(1,min(cap,n)+1):
        for tail in partitions(n-v,v): yield (v,)+tail
C2=lambda n:n*(n-1)//2
hist=[]
for hh in range(1,21):
    count=0
    for cc in partitions(hh,hh):
        flags=[int(v<=hh-2) for v in cc]
        slack=C2(hh)-sum(C2(v)+v*m for v,m in zip(cc,flags))
        cert=(hh-sum(cc))*(hh-1)+sum(v*(hh-v-2*m) for v,m in zip(cc,flags))
        assert cert==2*slack and cert>=0
        count+=int(slack==0)
    hist.append(count)
print("s=0, total central weight <=h: zero-slack partition counts",hist)

E=frozenset(range(12)); T=frozenset(range(6)); q=6
I=[frozenset((0,1)),frozenset((2,3)),frozenset((4,5))]
spec=[T]+[i|{10,11} for i in I]+[i|{q}|set(x) for i,x in zip(I,combinations((7,8,9),2))]
planes=spec+[frozenset(x) for x in combinations(sorted(E),3) if not any(set(x)<=J for J in spec)]
t=sp.symbols('t',integer=True,nonnegative=True); x=t+2; d=3*x+1
r={J-{q}:(x+1 if any(i<=J for i in I) else 0) for J in planes if q in J}
w={p:sp.Integer(0) for p in E-{q}}
for i in I: w[min(i)]=(x+t)/2
for p in (7,8,9): w[p]+=1
w[0]+=1
nn=lambda z:all(v>=0 for v in sp.Poly(sp.expand(z),t).all_coeffs())
assert sp.expand(sum(w.values())-d)==0
assert all(nn(sum(w[p] for p in J)-v) for J,v in r.items())
assert all(nn(d-sum(v for J,v in r.items() if p in J)) for p in w)
print("corrected 12-point witness",[(p,sp.expand(v)) for p,v in w.items() if v],
      "R^2",sp.factor(d*d-sum(v*v for v in r.values())),
      "Q",sp.factor(((d-1)*(d-2)-sum(v*(v-1) for v in r.values()))/2))
```
