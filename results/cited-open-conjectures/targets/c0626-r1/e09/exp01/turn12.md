```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from math import comb
import numpy as np

# Audit the final 32 joint-profile orbits using only actual C15^2 sumsets,
# with no projected quadruple-hole filter. Also check the sharp examples
# by indexed counts in invariant-factor coordinates (2,30,30).
C=((0,0),(0,1),(1,0),(1,1))
def sym(cap,p):
    x,y=cap[-1]
    return [f for f in permutations(range(4)) if all(
        (cap[f[0]][i]+x*(cap[f[2]][i]-cap[f[0]][i])+
         y*(cap[f[1]][i]-cap[f[0]][i])-cap[f[3]][i])%p==0 for i in (0,1))]
def margins(E,axis,p):
    co=[divmod(e,4)[axis] for e in E]
    piv=[co.index(i) for i in range(4)]
    free=[j for j in range(len(E)) if j not in piv]
    a=np.zeros((p**len(free),len(E)),dtype=np.int16)
    n=np.arange(len(a))
    a[:,piv]=-1
    for i,j in enumerate(free):
        a[:,j]=(n//p**i)%p
        a[:,piv[co[j]]]-=a[:,j]
    return a%p
def enc(x,y): return 15*(x%15)+y%15
def plus(x,y): return enc(x//15+y//15,x%15+y%15)
def times(a,x): return enc(a*(x//15),a*(x%15))
def joint(r,c): return enc(10*r[0]+6*c[0],10*r[1]+6*c[1])

# A fixed support has very few length-15 and length-30 spatial zeros
# that fit its capped multiplicities. Rather than using CRT kernels,
# split each candidate histogram in two and calculate all bounded sums.
from functools import cache
@cache
def half(t):
    layers=[set() for _ in range(sum(c for g,c in t)+1)]
    layers[0].add(0)
    for g,c in t:
        for _ in range(c):
            for j in range(len(layers)-1,0,-1):
                layers[j].update(plus(s,g) for s in layers[j-1])
    return tuple(frozenset(v) for v in layers)
def haszero(L,R,k):
    return any(any(times(-1,s) in R[k-j] for s in L[j])
               for j in range(max(0,k+1-len(R)),min(len(L),k+1)))
def sumlayer(L,R,k):
    return {plus(s,t) for j in range(max(0,k+1-len(R)),min(len(L),k+1))
            for s in L[j] for t in R[k-j]}

for D in (C,C[:3]+((1,2),)):
    acts=[tuple(4*f[i]+g[j] for i,j in product(range(4),repeat=2))
          for f in sym(C,3) for g in sym(D,5)]
    sites=[joint(C[i],D[j]) for i,j in product(range(4),repeat=2)]
    seen=set(); audit=Counter(); weighted=Counter(); example=None
    for k in (5,6):
        for E in combinations(range(16),k):
            if E in seen or len({e//4 for e in E})<4 or len({e%4 for e in E})<4: continue
            seen.update(tuple(sorted(f[e] for e in E)) for f in acts)
            a,b=margins(E,0,3),margins(E,1,5)
            v=((10*a[:,None,:]+6*b[None,:,:])%15).reshape(-1,k)
            v=v[(v.sum(axis=1)==41)&(v.min(axis=1)>0)]
            done=set()
            for counts in v:
                pr=tuple(zip(E,map(int,counts)))
                if pr in done: continue
                orb={tuple(sorted((f[e],n) for e,n in pr)) for f in acts}
                done.update(orb)
                t=tuple((sites[e],n) for e,n in pr)
                L,R=half(t[:k//2]),half(t[k//2:])
                if haszero(L,R,15) or haszero(L,R,30): continue
                attainable=sumlayer(L,R,13)|sumlayer(L,R,28)
                H={h for h in range(225) if times(-1,h) not in attainable}
                assert len(H)==15
                h=min(H)
                subgroup={plus(g,times(-1,h)) for g in H}
                assert {plus(x,y) for x in subgroup for y in subgroup}==subgroup
                generator=next(g for g in subgroup if len({times(i,g) for i in range(15)})==15)
                # Incidence inversion gives singleton s in (H+H+H+H-H-H-H)/4 = H/4.
                # If an odd label supplies pair sum u=2s, then 2u=4s is in H.
                bad=sorted(n for g,n in t if times(2,g) not in H)
                key=(k,tuple(bad))
                audit[key]+=1; weighted[key]+=len(orb)
                assert len(bad)>2 or sum(n>1 for n in bad)>1
                if example is None:
                    example=(pr,h,generator,tuple(bad))
    print("mod5 cap",D,"(support size, inaccessible site counts): (orbits, profiles)",
          [(key,audit[key],weighted[key]) for key in sorted(audit)])
    print("first explicit profile, hole-coset offset and generator (15*x+y), inaccessible counts:",
          example,flush=True)
    half.cache_clear()

# Validate the even-label rigidity criterion independently in both projections.
for p in (3,5):
    def sm(u,v): return p*((u//p+v//p)%p)+(u%p+v%p)%p
    count=0
    for a,b,c,d in combinations_with_replacement(range(p*p),4):
        partitions={tuple(sorted(q)) for q in (
            (sm(a,b),sm(c,d)),(sm(a,c),sm(b,d)),(sm(a,d),sm(b,c)))}
        rigid=len(partitions)==1
        assert rigid==(max(Counter((a,b,c,d)).values())>=3)
        count+=rigid
    print("p",p,"rigid four-endpoint multisets",count,"of",comb(p*p+3,4))

# Enumerate the nonzero multiplicity choices; binomials count indices.
# T=e1 e2^[29] e3^[29]; appending (1,1,1) makes a minimal zero sum.
def indexed(z,append,k):
    n=0
    for a,b,c,d in product(range(2),range(30),range(30),range(append+1)):
        j=k-a-b-c-d
        if 0<=j<=z and (a+d)%2==(b+d)%30==(c+d)%30==0:
            n+=comb(z,j)*comb(29,b)*comb(29,c)
    return n
for z,d,k in [(59,0,60),(60,0,60),(29,1,30)]:
    print("zeros, append, length, k, indexed N_k:",z,d,z+59+d,k,indexed(z,d,k))
```
