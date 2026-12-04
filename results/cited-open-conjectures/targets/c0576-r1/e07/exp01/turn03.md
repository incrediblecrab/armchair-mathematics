```python
from itertools import combinations, permutations, product
from math import comb
from functools import lru_cache

def mask(s):
    return sum(1 << (int(i)-1) for i in s)
def lab(f):
    return ''.join(str(i+1) for i in range(8) if f>>i&1)
def sub(f,g):
    return f&g==f
def C(t,k):
    return comb(t,k) if t>=k else 0

E=255
pairs=[17<<i for i in range(4)]
nonbases={a|b for a,b in combinations(pairs,2)}-{mask('1357')}
def rank(f):
    return min(4,f.bit_count())-int(f in nonbases)
R={f:rank(f) for f in range(256)
   if all(rank(f|1<<i)>rank(f) for i in range(8) if not f>>i&1)}
lines=[f for f in R if R[f]==2]
planes=[f for f in R if R[f]==3]
points=[1<<i for i in range(8)]
inH={H:[l for l in lines if sub(l,H)] for H in planes}
over={l:[H for H in planes if sub(l,H)] for l in lines}

# Necessary disjoint-packing tests on all upper rank-gap >=3 intervals.
def packs(u,h):
    opts=sorted(((h[f],f^u) for f in lines+planes
                 if sub(u,f) and h[f]>0),reverse=True)
    @lru_cache(None)
    def best(rem):
        return max((t+best(rem^s) for t,s in opts if sub(s,rem)),default=0)
    return best(E^u)<=12

# Automorphisms of the original matroid.
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flips in product(range(2),repeat=4):
        a=[1<<(pi[i%4]+4*((i//4)^flips[i%4])) for i in range(8)]
        autos.append(tuple(sum(a[i] for i in range(8) if f>>i&1) for f in range(256)))
assert len(autos)==64

def enum(T,four):
    group=[p for p in autos if p[T]==T and {p[l] for l in four}==four]
    ext=[l for l in lines if not sub(l,T)]
    seen=set()
    out=[]
    num=[0]*3
    for t1,t2 in combinations(ext,2):
        two=(t1,t2)
        if two!=min(tuple(sorted((p[t1],p[t2]))) for p in group): continue
        b={l:4 if l in four else 2 if l in two else 0 for l in lines}
        # Minimum plane height from packing on [0,H] and [p,H].
        c={}
        for H in planes:
            active=[l for l in inH[H] if b[l]]
            lo=max([0]+[sum(b[l] for l in active if p&l) for p in points]+
                   [b[l]+b[k] for l,k in combinations(active,2) if not l&k])
            c[H]=lo
        if c[T]>10: continue
        c[T]=10
        cap={H:(10 if H==T else 2+b.get(H&T,0)) for H in planes}
        if any(c[H]>cap[H] for H in planes): continue
        delta={l:12+(len(over[l])-1)*b[l]-sum(c[H] for H in over[l]) for l in lines}
        if min(delta.values())<0: continue
        V=12**3-sum(t**3 for t in c.values())+sum(
            (len(over[l])-1)*b[l]**3-3*delta[l]*b[l]**2 for l in lines)
        P=comb(11,3)-sum(C(t,3) for t in c.values())+sum(
            (1-delta[l])*C(b[l],2)+(len(over[l])-1)*C(b[l],3) for l in lines)
        moves=[]
        for H in planes:
            t=c[H]
            if t+2>cap[H] or min(delta[l] for l in inH[H])<2: continue
            dv=t**3-(t+2)**3+6*sum(b[l]**2 for l in inH[H])
            dp=C(t,3)-C(t+2,3)+2*sum(C(b[l],2) for l in inH[H])
            moves.append((H,dv,dp))
        for n in range(3):
            for M in combinations(moves,n):
                v=V+sum(x[1] for x in M)
                p=P+sum(x[2] for x in M)
                if v<=0 or p>=0: continue
                extra=tuple(sorted(x[0] for x in M))
                if any(delta[l]<2*sum(sub(l,H) for H in extra) for l in lines): continue
                key=min((tuple(sorted(q[l] for l in two)),tuple(sorted(q[H] for H in extra)))
                        for q in group)
                if key in seen: continue
                seen.add(key)
                num[0]+=1
                h={**b,**c}
                for H in extra: h[H]+=2
                if not packs(0,h):continue
                num[1]+=1
                if not all(packs(u,h) for u in points):continue
                num[2]+=1
                out.append((lab(T),tuple(sorted(map(lab,four))),tuple(map(lab,two)),
                            tuple(map(lab,extra)),v,p))
    print("template",lab(T),sorted(map(lab,four)),"counts",num)
    return out

# All inequivalent four-cycles within a four-element tallest plane.
res=[]
tested=set()
for T in sorted(nonbases):
    for four0 in combinations(inH[T],4):
        four=set(four0)
        if not all(sum(sub(p,l) for l in four)==2 for p in points if sub(p,T)):continue
        key=min((q[T],tuple(sorted(q[l] for l in four))) for q in autos)
        if key in tested:continue
        tested.add(key)
        res.extend(enum(T,four))
print("inequivalent surviving height profiles",len(res))
for x in res:print(x)
```
