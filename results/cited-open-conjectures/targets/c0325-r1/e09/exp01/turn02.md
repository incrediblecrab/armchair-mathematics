```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pysat.card import CardEnc
from pysat.solvers import Solver

# Search ALL 20--31-line subarrangements of the 31-line H4 restriction,
# without assuming a chain of simplicial single-line deletions exists.
Z=(0,0)
def mul(x,y):
    a,b=x; c,d=y
    return a*c+b*d,a*d+b*c+b*d
def sub(x,y):
    return x[0]-y[0],x[1]-y[1]
def canon(v):
    u=next((x for x in v if x!=Z),None)
    if u is None: return None
    a,b=u
    w=[mul(x,(a+b,-b)) for x in v]
    g=reduce(gcd,(abs(k) for x in w for k in x))
    if next(x for x in w if x!=Z)[0]<0: g=-g
    return tuple((a//g,b//g) for a,b in w)
def cross(u,v):
    return canon([sub(mul(u[i],v[j]),mul(u[j],v[i]))
                  for i,j in ((1,2),(2,0),(0,1))])
def dot(u,v):
    w=[mul(a,b) for a,b in zip(u,v)]
    return tuple(map(sum,zip(*w)))

roots=set()
for i,s in product(range(4),(-2,2)):
    roots.add(tuple((s,0) if j==i else Z for j in range(4)))
roots.update(tuple((s,0) for s in w) for w in product((-1,1),repeat=4))
for perm in permutations(range(4)):
    if sum(i>j for i,j in combinations(perm,2))%2: continue
    for signs in product((-1,1),repeat=3):
        v=[Z]+[(a*s,b*s) for (a,b),s in zip(((1,0),(0,1),(-1,1)),signs)]
        roots.add(tuple(v[i] for i in perm))
A=tuple(sorted({canon(v[1:]) for v in roots}-{None}))
n=len(A); assert n==31
idx={a:i for i,a in enumerate(A)}
D=defaultdict(set)
for i,j in combinations(range(n),2):
    D[cross(A[i],A[j])].update((i,j))
F=list(D.values())

# Only actual real linear symmetries are used, including for any later
# chamber calculation. These are reflections in roots perpendicular to e0.
gens=set()
for v in roots:
    if v[0]!=Z: continue
    u=v[1:]; assert dot(u,u)==(4,0)
    def reflect(x):
        d=dot(x,u)
        return canon([sub((2*a,2*b),mul(d,t)) for (a,b),t in zip(x,u)])
    gens.add(tuple(idx[reflect(x)] for x in A))
ident=tuple(range(n)); G={ident}; todo=[ident]
while todo:
    h=todo.pop()
    for g in gens:
        f=tuple(g[j] for j in h)
        if f not in G: G.add(f); todo.append(f)
reps=sorted({min(g[i] for g in G) for i in range(n)})
print("projective group order and singleton orbits:",len(G),
      [(p,len({g[p] for g in G})) for p in reps],flush=True)

def build(p,threshold):
    R=lambda i:i+1
    B=lambda i:n+i+1
    K=lambda i:2*n+i+1
    C=[[K(p)],[-R(p)],[-B(p)]]
    rest=sorted(set(range(n))-{p})
    for i in rest:
        C.extend(([-R(i),-B(i)],[-R(i),K(i)],[-B(i),K(i)],
                  [-K(i),R(i),B(i)]))
    for L in F:
        if p in L:
            for i,j in combinations(sorted(L-{p}),2):
                C.extend(([-R(i),-B(j)],[-B(i),-R(j)]))
        else:
            for i,j in combinations(sorted(L),2):
                T=sorted(L-{i,j})
                # A same-color pair requires an opposite-color owner.
                C.extend(([-R(i),-R(j)]+[B(k) for k in T],
                          [-B(i),-B(j)]+[R(k) for k in T]))
                # Two red and two blue on the same flat are forbidden.
                for k,l in combinations(T,2):
                    C.append([-R(i),-R(j),-B(k),-B(l)])
    top=3*n
    for vs,b in (([K(i) for i in rest],threshold-1),
                 ([R(i) for i in rest],7),([B(i) for i in rest],7)):
        enc=CardEnc.atleast(vs,bound=b,top_id=top)
        C.extend(enc.clauses); top=max(top,enc.nv)
    return C

survivors={}
for p in reps:
    stab=[g for g in G if g[p]==p]
    counts=Counter()
    with Solver(name='g4',bootstrap_with=build(p,20)) as S:
        while S.solve():
            model=set(S.get_model())
            U=frozenset(i for i in range(n) if 2*n+i+1 in model)
            R=frozenset(i for i in U if i+1 in model)
            B=U-R-{p}
            assert p in U and len(U)>=20 and min(len(R),len(B))>=7
            flats=[L&U for L in F if len(L&U)>=2]
            for L in flats:
                sizes=[len(L&T) for T in ({p},R,B)]
                assert sizes.count(0)==1 and 1 in sizes
            h=Counter(map(len,flats))
            w=sum((m-1)*k for m,k in h.items())
            a,b=sorted((len(R),len(B))); assert w==a+b+a*b
            sim=sum((3-m)*k for m,k in h.items())==3
            mod=any(all(L&M for M in flats) for L in flats)
            images={frozenset(g[i] for i in U) for g in stab}
            counts[len(U),sim,mod]+=len(images)
            for V in images:
                S.add_clause([-(2*n+i+1) if i in V else 2*n+i+1 for i in range(n)])
            if sim and not mod:
                key=min(tuple(sorted(g[i] for i in U)) for g in G)
                if key not in survivors:
                    survivors[key]=(p,sorted(R),sorted(B))
                    print("SURVIVOR indices in lexicographic canonical H4 list:",
                          survivors[key],"multiplicities:",sorted(h.items()),flush=True)
    print("singleton",p,"nice supports by (size,simplicial,modular):",
          sorted(counts.items()),flush=True)
    if not counts:
        # Distinguish the effect of the 20-plane cutoff from the lower
        # bound seven on both colors. This is a decision, not an enumeration.
        with Solver(name='g4',bootstrap_with=build(p,15)) as S:
            feasible=S.solve()
            print("same singleton; any size with both colors >=7:",feasible,flush=True)
print("distinct nonmodular simplicial survivor orbits:",len(survivors))
```
