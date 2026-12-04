```python
from itertools import combinations as cb, permutations, product, combinations_with_replacement as cwr
from collections import Counter, defaultdict
from math import prod, factorial
from importlib.util import find_spec
from shutil import which
print("solvers", {p:bool(find_spec(p)) for p in ("ortools","z3","pysat","pyscipopt","highspy")},
      {p:which(p) for p in ("z3","scip","cbc")}, flush=True)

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
    orb={tuple(sorted(g[x] for x in t)) for g in grp}
    left-=orb
    anchors=[]
    for A in F:
        X=tuple(A&x for x in t); G=[cl[A|x] for x in t]
        if max(rk[x] for x in X)<=2 and all(g&h==A for g,h in cb(G,2)):
            anchors.append((A,X))
    if all(min(rk[x] for x in X)==2 for A,X in anchors):
        assert len(anchors)==1
        reps.append((t,anchors[0][0]))
def profiles(t):
    gs=[g for g in grp if {g[x] for x in t}==set(t)]
    for v in product(range(3,6),repeat=3):
        if max(a+b for a,b in cb(v,2))>8: continue
        d=dict(zip(t,v))
        if v==min(tuple(d[g[x]] for x in t) for g in gs): yield v
ints=[(P,B,[G^P for G in F if G not in (P,B) and sub(P,G) and sub(G,B)])
      for P in F for B in F if P!=B and sub(P,B)]
rh={r:[h for h in H if sub(r,h)] for r in R}
lr={l:[r for r in R if sub(l,r)] for l in L}
lh={l:[h for h in H if sub(l,h)] for l in L}
lrh={(l,h):[r for r in lr[l] if sub(r,h)] for l in L for h in lh[l]}
def C(t,k): return prod(range(t-k+1,t+1))//factorial(k)

def scores(z):
    a=z[E]
    V=a**4-sum(z[h]**4 for h in H)
    Q=C(a-1,4)-sum(C(z[h],4) for h in H)
    for r in R:
        c=z[r]
        if not c: continue
        x=a-sum(z[h] for h in rh[r]); y=len(rh[r])-1
        V-=4*x*c**3+3*y*c**4
        Q+=sum(C(t-1,2)*(1-x-y*t) for t in range(3,c+1))
    for l in L:
        d=z[l]
        if not d: continue
        x=a-sum(z[r] for r in lr[l]); y=len(lr[l])-1
        uv=[(z[h]-sum(z[r] for r in lrh[l,h]),len(lrh[l,h])-1) for h in lh[l]]
        def vol(u,v): return 6*u*u*d*d+8*u*v*d**3+3*v*v*d**4
        V-=vol(x,y)-sum(vol(u,v) for u,v in uv)
        Q-=sum((t-1)*(C(x+y*t-1,2)-sum(C(u+v*t,2) for u,v in uv))
               for t in range(2,d+1))
    return V,Q
def from_y(y): return [sum(v for f,v in y.items() if sub(f,s)) for s in range(256)]
def llpp(y):
    supp=sorted(f for f,v in y.items() if v)
    V,Q=0,1
    for k in range(1,5):
        for fs in cwr(supp,k):
            mult=Counter(fs)
            def ok(gs):
                j=0
                for g in gs: j|=g
                return sum(mult[g] for g in gs)<rk[j]
            if not all(ok(gs) for n in range(1,len(mult)+1) for gs in cb(mult,n)): continue
            Q+=(-1)**k*prod(C(y[f],n) for f,n in mult.items())
            if k==4:
                V+=24//prod(factorial(n) for n in mult.values())*prod(y[f]**n for f,n in mult.items())
    return V,Q
from random import Random
rng=Random(261041631)
for _ in range(32):
    y={x:rng.randint(1,4) for x in rng.sample(L+R+H+[E],7)}
    z=from_y(y)
    assert scores(z)==llpp(y), (y,scores(z),llpp(y))

summary=defaultdict(list)
verified=0
for t,A in reps:
    for v in profiles(t):
        for q in range(sum(v)-8,min(v)+1):
            supports=list(zip(t,[c-q for c in v]))+[(E,8-sum(v)+q)]
            y={l:q for l in L if sub(l,A)}
            y[A]=-q
            y.update(supports)
            z=from_y(y)
            assert z[E]==8 and tuple(z[r] for r in t)==v
            V,Q=scores(z)
            assert (V,Q)==llpp(y)
            for P,B,mid in ints:
                new=A&B&~P
                if not P&A: new &= new-1
                atoms=[(new,q)]
                for f,w in supports:
                    if sub(f,B) and not sub(f,P): atoms.append(((f&~P)&-(f&~P),w))
                def mass(s): return sum((s&b).bit_count()*w for b,w in atoms)
                assert mass(B^P)==z[B]-z[P] and all(mass(g)>=z[g|P]-z[P] for g in mid)
            verified+=len(ints)
            summary[tuple(sorted(v)),q].append((V,Q))
for key,S in sorted(summary.items()):
    print(key,"seeds",len(S),"distinct (V,Q)",sorted(set(S)),flush=True)
print("exact interval certificates checked",verified)
```
