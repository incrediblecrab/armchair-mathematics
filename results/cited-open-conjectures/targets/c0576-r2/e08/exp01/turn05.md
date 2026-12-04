```python
from itertools import combinations as cb, permutations
from collections import Counter, defaultdict
from math import comb, prod, factorial
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

E=255
def m(*xs): return sum(1<<(i-1) for i in xs)
def sub(x,y): return x&y==x
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={m(i,j,i^j) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([m(*(p[j] for j in range(8) if s>>j&1)) for s in range(256)])
left={t for t in cb(R,3) if all(rk[x|y]==5 for x,y in cb(t,2))}
reps=[]
while left:
    t=min(left)
    left-={tuple(sorted(g[x] for x in t)) for g in grp}
    anc=[]
    for A in F:
        X=[A&x for x in t]; G=[cl[A|x] for x in t]
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)): anc.append((A,X))
    if all(min(map(rk.__getitem__,X))==2 for A,X in anc): reps.append((t,anc[0][0]))
rh={r:[h for h in H if sub(r,h)] for r in R}
lr={l:[r for r in R if sub(l,r)] for l in L}
lh={l:[h for h in H if sub(l,h)] for l in L}
lrh={(l,h):[r for r in lr[l] if sub(r,h)] for l in L for h in lh[l]}
def C(t,k): return prod(range(t-k+1,t+1))//factorial(k)
def scores(z):
    V=4096-sum(z[h]**4 for h in H)
    Q=35-sum(C(z[h],4) for h in H)
    for r in R:
        c=z[r]
        if c:
            x=8-sum(z[h] for h in rh[r]); y=len(rh[r])-1
            V-=4*x*c**3+3*y*c**4
            Q+=(1-x-y*c)*C(c,3)+y*C(c,4)
    for l in L:
        d=z[l]
        if not d: continue
        x=8-sum(z[r] for r in lr[l]); y=len(lr[l])-1
        uv=[(z[h]-sum(z[r] for r in lrh[l,h]),len(lrh[l,h])-1) for h in lh[l]]
        def vol(u,v): return 6*u*u*d*d+8*u*v*d**3+3*v*v*d**4
        V-=vol(x,y)-sum(vol(u,v) for u,v in uv)
        Q-=sum((t-1)*(C(x+y*t-1,2)-sum(C(u+v*t,2) for u,v in uv))
               for t in range(2,d+1))
    return V,Q

# One simultaneous LP: each strict interval of length >=3 has its own mass
# on every atom. An interval of length 2 is eliminated by summing atom floors.
ix={s:i for i,s in enumerate(F)}
N=len(F); eq=[]; ub=[]; ints=0
for P in F:
    for B in F:
        if B==P or not sub(P,B): continue
        ints+=1
        mid=[g for g in F if g not in (P,B) and sub(P,g) and sub(g,B)]
        atoms=[g for g in mid if rk[g]==rk[P]+1]
        k=rk[B]-rk[P]
        if k==1: ub.append({ix[P]:1,ix[B]:-1}); continue
        if k==2:
            ub.append({ix[P]:1-len(atoms),ix[B]:-1,**{ix[g]:1 for g in atoms}})
            continue
        aids={g:N+j for j,g in enumerate(atoms)}; N+=len(atoms)
        eq.append({ix[P]:1,ix[B]:-1,**{j:1 for j in aids.values()}})
        for g in mid:
            ub.append({ix[P]:-1,ix[g]:1,**{j:-1 for s,j in aids.items() if sub(s,g)}})
def matrix(rows):
    a,b,c=zip(*((i,j,v) for i,row in enumerate(rows) for j,v in row.items()))
    return coo_matrix((c,(a,b)),shape=(len(rows),N)).tocsr()
U,T=matrix(ub),matrix(eq); ZU=np.zeros(len(ub)); ZT=np.zeros(len(eq))
print("full model:",ints,"intervals;",N,"variables;",U.shape[0],T.shape[0],"rows",flush=True)
rng=np.random.default_rng(81519)
stats=defaultdict(Counter); ranges=defaultdict(list); seen=defaultdict(set)
# Integral LP vertices are only probes; do not infer exhaustive exclusion.
# Bias toward high hyperplanes, concentrated line weights and dense faces.
start=monotonic(); hit=False
for v in [(3,3,3),(3,3,4),(3,3,5),(3,4,4),(4,4,4)]:
    for i,(t,A) in enumerate(reps):
        if monotonic()-start>255 or hit: break
        for perm in sorted(set(permutations(v))):
            gs=[g for g in grp if {g[x] for x in t}==set(t)]
            val=dict(zip(t,perm))
            if perm!=min(tuple(val[g[x]] for x in t) for g in gs): continue
            bounds=[(0,8)]*N
            for s in F:
                if rk[s]<=1: bounds[ix[s]]=(0,0)
            bounds[ix[E]]=(8,8)
            for s in t: bounds[ix[s]]=(val[s],val[s])
            for s in t: bounds[ix[A&s]]=(sum(v)-8,8)
            for j in range(8):
                obj=np.zeros(N)
                for s in L+R+H:
                    obj[ix[s]]=rng.normal() + (-1,0,1,0)[j%4]
                if j>=4:
                    S=(L,H,H,R)[j-4]
                    obj[ix[S[rng.integers(len(S))]]]-=250
                ans=linprog(obj,A_ub=U,b_ub=ZU,A_eq=T,b_eq=ZT,bounds=bounds,method="highs")
                if not ans.success:
                    stats[v]["LP status "+str(ans.status)]+=1; continue
                x=ans.x[:len(F)]
                if max(abs(x-np.rint(x)))>1e-7:
                    stats[v]["fractional"]+=1; continue
                z={s:int(round(x[ix[s]])) for s in F}
                key=tuple(z.values())
                if key in seen[v]: continue
                seen[v].add(key); V,Q=scores(z)
                stats[v]["distinct integral"]+=1
                if V>0:
                    ranges[v].append((Q,V,i,perm))
                elif Q<0: stats[v]["negative nonbig"]+=1
                if V>0 and Q<0:
                    print("CANDIDATE for exact certification",tuple(map(lab,t)),perm,
                          V,Q,{lab(s):k for s,k in z.items() if k},flush=True)
                    hit=True; break
            if hit: break
    print(v,dict(stats[v]),"least (Q,V,orbit,ordered heights) at V>0",
          min(ranges[v],default=None),"elapsed",round(monotonic()-start,1),flush=True)
    if hit or monotonic()-start>255: break
```
