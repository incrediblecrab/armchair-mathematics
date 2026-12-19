```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache

E=255
def sub(x,y): return x&y==x
def primal(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1:v|={w^i for w in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+primal(E^s)-3 for s in range(256)]
fl=[f for f in range(256) if all(rk[f]<rk[f|1<<i] for i in range(8) if not f>>i&1)]
P,L,R,H=[[f for f in fl if rk[f]==k] for k in range(1,5)]
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])

# Enumerate ALL heavy triple supports at h=4, max line <=2, including
# nonspanning pairs and height-four triples (not covered by the matching run).
def okpair(r,s):
    return rk[r|s]==5 or (r&s).bit_count()==2
def extend(S,r):
    if any(not okpair(r,s) for s in S):return False
    spanning=[s for s in S if rk[r|s]==5]
    if any(rk[s|t]==5 for s,t in combinations(spanning,2)):return False
    W=S+(r,)
    forced={s&t for s,t in combinations(W,2) if rk[s|t]<5}
    return all(sub(l,s) or rk[l|s]==5 for l in forced for s in W)
def stab(S,G):
    a=set(S)
    return [g for g in G if {g[r] for r in S}==a]
def canonical(S,G):return min(tuple(sorted(g[s] for s in S)) for g in G)
levels=[{()}]
while levels[-1]:
    new=set()
    for S in levels[-1]:
        avail={r for r in R if r not in S and extend(S,r)}
        G=stab(S,perms)
        while avail:
            r=min(avail)
            avail-={g[r] for g in G}
            new.add(canonical(S+(r,),perms))
    levels.append(new)
print("heavy support orbit counts",[(i,len(s)) for i,s in enumerate(levels)],flush=True)

D=Counter(); viable=Counter(); examples={}; total=0
for S in (S for lev in levels for S in lev):
    G=stab(S,perms)
    edges=[(r,s) for r,s in combinations(S,2) if rk[r|s]<5]
    forced={r&s for r,s in edges}
    can4=[r for r in S if all(r not in e for e in edges)]
    y4sets=set(t for k in range(len(can4)+1) for t in combinations(can4,k))
    while y4sets:
        U=min(y4sets);y4sets-={tuple(sorted(g[r] for r in U)) for g in G}
        J=stab(U,G)
        Y={r:3+(r in U) for r in S}
        eligible=[l for l in L if all(sub(l,r) or rk[l|r]==5 for r in S)]
        assert forced<=set(eligible)
        def compatible(l,t):
            return not l&t or l|t in U
        if not all(compatible(l,t) for l,t in combinations(forced,2)):continue
        eligible=[l for l in eligible if l not in forced and all(compatible(l,t) for t in forced)]
        sets=set()
        def visit(T,rest):
            sets.add(tuple(sorted(T)))
            for j,l in enumerate(rest):visit(T+(l,),[u for u in rest[j+1:] if compatible(l,u)])
        visit(tuple(forced),eligible)
        while sets:
            T=min(sets); orbit={tuple(sorted(g[t] for t in T)) for g in J}
            assert orbit<=sets
            sets-=orbit
            b={h:max([0]+[Y[r] for r in S if sub(r,h)]+[
                2+sum(Y[r]-2 for r in S if sub(l,r) and sub(r,h)) for l in T if sub(l,h)]
                +[4 for l,t in combinations(T,2) if sub(l|t,h)]) for h in H}
            if max(b.values())>4:continue
            def B(t):return t*(t-1)//2
            def Q(b):
                v=35-sum(z==4 for z in b.values())
                for r,y in Y.items():
                    hh=[h for h in H if sub(r,h)]
                    v+=-4+sum(b[h]-3 for h in hh)
                    if y==4:v+=3*(-3+sum(b[h]-4 for h in hh))
                for l in T:
                    above=[r for r in S if sub(l,r)]
                    v-=B(-4+sum(Y[r]-2 for r in above))
                    v+=sum(B(b[h]-2-sum(Y[r]-2 for r in above if sub(r,h))) for h in H if sub(l,h))
                return v
            q0=Q(b)
            weights={h:Q({**b,h:4})-q0 for h in H if b[h]<4}
            for h in H:
                if b[h] in (0,2):
                    assert all(Q({**b,h:v})==q0 for v in range(b[h],4))
            key=len(S),len(U),len(T)
            size=len(perms)*len(orbit)//len(J)
            D[key]+=1;total+=size
            if q0+sum(min(w,0) for w in weights.values())<0:
                viable[key]+=1
                examples.setdefault(key,(S,U,T,q0,Counter(weights.values())))
print("labelled structural branches",total,"orbits",sum(D.values()),"Euler viable",sum(viable.values()),flush=True)
for k in sorted(D):
    print(k,"orbits",D[k],"possible negative before interval cuts",viable[k],
          "example" if viable[k] else "",examples.get(k,""))
```
