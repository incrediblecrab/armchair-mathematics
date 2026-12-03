```python
from itertools import product, combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np

# Independent 53-term test. The preceding run proved the needed 17-term
# disjunction. Six disjoint three-pair zeros mod 3 therefore suffice.
# With <=5 singletons D(C9^3)=25 suffices directly (weight a quad by 2).
V = tuple(range(9))
def add(a,b):
    return 3*((a//3+b//3)%3)+(a%3+b%3)%3
def neg(a):
    return 3*(-(a//3)%3)+(-(a%3))%3
def xor(C):
    t=0
    for s in C: t ^= s
    return t

# After extracting five triples, enumerate ALL eight-pair remainders.
triples=[c for c in combinations_with_replacement(V,3)
         if add(add(c[0],c[1]),c[2])==0]
def contains(h,c):
    return all(h[x]>=c.count(x) for x in set(c))
ext={h for h in product(range(3),repeat=9)
     if sum(h)==8 and not any(contains(h,c) for c in triples)}
assert all(sorted(x for x in h if x)==[2]*4 for h in ext)

# Try adding back each possible zero triple. A replacement disjoint
# packing of two triples would extend the other four to six.
back=Counter()
for h in ext:
    for c in triples:
        v=list(h)
        for x in c: v[x]+=1
        for d in triples:
            if not contains(v,d): continue
            u=v.copy()
            for x in d: u[x]-=1
            if any(contains(u,e) for e in triples): break
        else:
            assert len(set(c))==1 and h[c[0]]==2
            back['rigid']+=1
            continue
        back['repack']+=1

# A site with >=9 pairs is eliminated by reserving nine there,
# translated to zero mod 3: D_4(C3^2)=14 on the other 14 pairs,
# then D(C3^2 x C9)=13 with the pair-count tag.
profiles=((8,8,5,2),(8,5,5,5))
hs=set()
for h in ext:
    P=[i for i in V if h[i]]
    for profile in profiles:
        for w in set(permutations(profile)):
            g=[0]*9
            for i,n in zip(P,w): g[i]=n
            hs.add(tuple(g))

# Compare every single replacement and every sum-preserving two-pair
# replacement to the ENTIRE allowable histogram set, not just its orbit.
for h in hs:
    P=[i for i in V if h[i]]
    for a in P:
        for b in V:
            if a==b: continue
            v=list(h); v[a]-=1; v[b]+=1
            assert tuple(v) not in hs
    for a,b in combinations_with_replacement(P,2):
        for c in V:
            d=add(add(a,b),neg(c))
            if sorted((a,b))==sorted((c,d)): continue
            v=list(h); v[a]-=1; v[b]-=1; v[c]+=1; v[d]+=1
            assert tuple(v) not in hs

aff=[]
for a,b,c,d in product(range(3),repeat=4):
    if (a*d-b*c)%3:
        for t in V:
            aff.append([add(t,3*((a*(i//3)+b*(i%3))%3)+(c*(i//3)+d*(i%3))%3) for i in V])
Q=[C for C in combinations(range(1,8),4) if xor(C)==0]
I=np.array([[1 if s in C else -1 for C in Q] for s in range(1,8)])
A=np.array([[int(s in C) for s in range(1,8)] for C in Q])
assert np.array_equal(I@A,4*np.eye(7,dtype=int))

# F is the SIGNED indexed subset count modulo 3 in C9^3, tagged by
# pair count. This tests ALL lifts: changing a pair by 3v changes its
# factor 1-[g] by an augmentation-ideal element of degree >=3.
# The other 22 factors give total degree >=25, whereas the top degree
# in F3[C9^3] is 24. Likewise F is constant on residue fibers mod 3.
seen=set(); stats=Counter()
for h in sorted(hs):
    if h in seen: continue
    orbit={tuple(h[i] for i in f) for f in aff}
    assert orbit<=hs
    seen.update(orbit)
    F=np.zeros((9,9,9),dtype=np.int16); F[0,0,0]=1
    for i,n in enumerate(h):
        for _ in range(n):
            F=(F-np.roll(F,(1,i//3,i%3),(0,1,2)))%3
    assert all(np.array_equal(F,np.roll(F,3,axis)) for axis in range(3))
    stats['orbits']+=1
    if F[0,0,0]!=1:
        stats['pair_excluded']+=1
        print("53",h,"orbit",len(orbit),"signed identity",int(F[0,0,0]))
        continue
    H=[i for i in V if F[-2,-(i//3),-(i%3)]==0]
    assert len(H)<=3
    P={i for i in V if h[i]}
    alive=0
    for v in product(H,repeat=7):
        a=np.array(v)
        sing=3*((I@(a//3))%3)+(I@(a%3))%3
        odd={add(int(i),int(i)) for i in sing}
        # Singleton swaps force monochromatic odd labels; every pairing
        # of four even-label endpoints must preserve its two sums, so
        # all but one even endpoint agree. At most one site can be
        # supplied exclusively by that label, since each site has >=2.
        if len(P-odd)<=1: alive+=1
    stats['quad_assignments']+=len(H)**7
    stats['survivors']+=alive
    print("53",h,"orbit",len(orbit),"quad holes",H,
          "quad assignments",len(H)**7,"survivors",alive)
assert seen==hs
print("53 extrema",len(ext),"add-back",dict(back),"histograms",len(hs),"totals",dict(stats))
```
