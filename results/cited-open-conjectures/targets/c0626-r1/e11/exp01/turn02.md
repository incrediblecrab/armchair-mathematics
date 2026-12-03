```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

V = range(9)
def add(a,b):
    return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
def sm(xs):
    a=0
    for b in xs: a=add(a,b)
    return a
def hist(xs):
    h=[0]*9
    for x in xs: h[x]+=1
    return tuple(h)
def sub(h,u):
    return tuple(a-b for a,b in zip(h,u))
def plus(h,u):
    return tuple(a+b for a,b in zip(h,u))

# At m=9, six disjoint triple blocks leave the already checked length 17.
# Otherwise five leave eight pairs with no zero triple modulo 3.
Z=[hist(c) for c in combinations_with_replacement(V,3) if sm(c)==0]
def contains(h,u):
    return all(a>=b for a,b in zip(h,u))
R=[h for h in product(range(3),repeat=9) if sum(h)==8
   and not any(contains(h,z) for z in Z)]
assert all(sorted(x for x in r if x)==[2]*4 for r in R)
surv=Counter()
pool=set()
for r in R:
    supp=[x for x in V if r[x]]
    good=[]
    for z in Z:
        h=plus(r,z)
        if not any(contains(h,u) and any(contains(sub(h,u),v) for v in Z) for u in Z):
            good.append(z)
    assert set(good)=={hist([x]*3) for x in supp}
    surv[len(good)]+=1
    for xs in combinations_with_replacement(supp,5):
        h=plus(r,tuple(3*n for n in hist(xs)))
        if max(h)<9: pool.add(h)
print("8-pair residuals; one-block trials; accepted per residual:",len(R),len(R)*len(Z),surv)
print("23-pair candidate histograms:",len(pool),Counter(tuple(sorted((n for n in h if n),reverse=True)) for h in pool))

# Exhaust all changes of one pair (singleton swap) or two pairs
# (rewiring four endpoints preserves their total spatial sum).
single=twin=0
for h in pool:
    for x in V:
        if not h[x]: continue
        r=sub(h,hist([x]))
        for y in V:
            if x!=y and plus(r,hist([y])) in pool: single+=1
    for ab in combinations_with_replacement(V,2):
        u=hist(ab)
        if not contains(h,u): continue
        r=sub(h,u)
        for cd in combinations_with_replacement(V,2):
            if cd!=ab and sm(cd)==sm(ab) and plus(r,hist(cd)) in pool: twin+=1
print("distinct admissible histogram changes, one/two pairs:",single,twin)
assert single==twin==0

aff=[]
for a,b in product(V,repeat=2):
    if (a%3*(b//3)-b%3*(a//3))%3:
        for t in V:
            aff.append(tuple(sm([t]+[a]*(x%3)+[b]*(x//3)) for x in V))
def act(h,p):
    g=[0]*9
    for x in V: g[p[x]]=h[x]
    return tuple(g)
def ring(h,m):
    # Coefficient array of prod(1-[1,x,y])^h in F_3[C_m^3].
    # Frobenius powers implement exact factors, not sampled lifts.
    f=np.zeros((m,m,m),dtype=np.int16)
    f[0,0,0]=1
    for x,c in enumerate(h):
        d=1
        while c:
            for _ in range(c%3):
                f=(f-np.roll(f,(d,d*(x%3),d*(x//3)),axis=(0,1,2)))%3
            c//=3
            d*=3
    return f
while pool:
    h=min(pool)
    orb={act(h,p) for p in aff}
    assert orb<=pool
    pool-=orb
    f=ring(h,9)
    c=int(f[0,0,0])
    l=[(int(f[idx])-c)%3 for idx in [(1,0,0),(0,1,0),(0,0,1)]]
    t,x,y=np.ogrid[:9,:9,:9]
    assert np.array_equal(f,(c+l[0]*t+l[1]*x+l[2]*y)%3)
    holes=[b for b in V if f[-2,-(b%3),-(b//3)]==0]
    print("orbit",len(orb),"sites/counts",[(i,n) for i,n in enumerate(h) if n],
          "f=(constant,time,x,y)",[c]+l,"quad residue holes",holes)
```

