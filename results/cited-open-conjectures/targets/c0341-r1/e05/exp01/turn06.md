```python
import itertools as it
import random
from collections import Counter, deque
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Independent audit on ordinary subdivisions: full-graph parity distances,
# the specified three-distribution LP, and direct expanded-graph colorings.
rng = random.Random(930173)
F = (0,1,2)
faces = [(0,1,5),(0,4,5),(3,4,5)]
T = list(it.combinations(F,2))
P = [e for e in it.combinations(range(6),2) if e[0]%3 != e[1]%3 and e not in T]
E = T+P
seeds = [
    (1,1,1,1,4,1,4,2,2), (1,1,1,1,2,3,4,2,2),
    (1,1,1,2,2,2,4,3,2), (1,1,2,1,1,2,1,1,2),
    (1,1,2,1,4,2,3,1,2), (1,1,2,1,2,4,3,1,2),
]
def orient(ls,p):
    def f(i):
        return 3*(i//3)+p[i%3]
    d = {tuple(sorted((f(i),f(j)))):l for (i,j),l in zip(P,ls)}
    return tuple(d[e] for e in P)
caps = sorted({orient(s,p) for s in seeds for p in it.permutations(F)})

def cover(es):
    d = np.full((24,24),999,dtype=np.int32)
    np.fill_diagonal(d,0)
    for i,j,l in es:
        for b in range(2):
            x,y = 2*i+b,2*j+(b^(l&1))
            d[x,y] = d[y,x] = min(d[x,y],l)
    for v in range(24):
        np.minimum(d,d[:,v,None]+d[None,v,:],out=d)
    return d
def og(d):
    return int(np.diag(d[::2,1::2]).min())

bits = (np.arange(64) >> np.arange(6)[:,None]) & 1
def part(j,v):
    a = np.zeros(192,dtype=np.int32)
    a[64*j:64*j+64] = v
    return a
def equalities(f):
    A,b = [],[]
    for j in range(3):
        for v,r in [(np.ones(64,dtype=int),7)]+[(s,3) for s in bits]:
            A.append(part(j,v)); b.append(r)
    for j,face in enumerate((F,f),1):
        for s in range(8):
            pattern = ((s>>np.arange(3))&1)[:,None]
            A.append(part(0,(bits[list(face)]==pattern).all(axis=0))-
                     part(j,(bits[:3]==pattern).all(axis=0)))
            b.append(0)
    return np.array(A),np.array(b)
def lp(eq,be,ls):
    A = np.array([part(j,(bits[i]^bits[v])!=(l%2))
                  for j,(ee,ll) in enumerate(zip((E,P,P),ls))
                  for (i,v),l in zip(ee,ll)])
    b = np.array(sum((list(s) for s in ls),[]))
    res = linprog(np.zeros(192),A_ub=A,b_ub=b,A_eq=eq,b_eq=be,method="highs-ds")
    assert res.success,res.message
    w = [Fraction(float(x)).limit_denominator(10**7) for x in res.x]
    D = lcm(*(x.denominator for x in w))
    # Python-integer arithmetic: no tolerances or fixed-width products.
    z = np.array([int(x*D) for x in w],dtype=object)
    assert min(z)>=0 and all(eq@z==be.astype(object)*D) and all(A@z<=b.astype(object)*D)
    return D

K = [x for x in range(128) if x.bit_count()==3]
dis = {x:[y for y in K if not x&y] for x in K}
def explicit(es):
    # Find actual terminal sets; then extend every original path once.
    adj = [[] for _ in range(12)]
    for i,j,l in es:
        adj[i].append((j,l)); adj[j].append((i,l))
    def ok(x,y,l):
        t = (x&y).bit_count()
        return (1+2*t if l%2 else 2*(3-t))<=l
    def search(a):
        if len(a)==12:
            return a
        opts = [(v,[y for y in K if all(ok(a[j],y,l) for j,l in adj[v] if j in a)])
                for v in range(12) if v not in a]
        v,ys = min(opts,key=lambda z:len(z[1]))
        for y in ys:
            sol = search({**a,v:y})
            if sol is not None:
                return sol
    sets = search({0:7})
    assert sets is not None
    palette = [sets[v] for v in range(12)]
    expanded = [[] for _ in palette]
    for i,j,l in es:
        levels = [{sets[i]:None}]
        for _ in range(l):
            levels.append({y:x for x in levels[-1] for y in dis[x]})
        assert sets[j] in levels[-1]
        xs = [sets[j]]
        for k in range(l,0,-1):
            xs.append(levels[k][xs[-1]])
        path = [i]
        for x in xs[-2:0:-1]:
            path.append(len(palette)); palette.append(x); expanded.append([])
        path.append(j)
        assert len(path)==l+1
        for u,v in zip(path,path[1:]):
            expanded[u].append(v); expanded[v].append(u)
    assert all(x.bit_count()==3 for x in palette)
    assert all(not palette[u]&palette[v] for u,ns in enumerate(expanded) for v in ns)
    n = len(expanded)
    def bfs(u):
        dist = [-1]*(2*n)
        dist[2*u]=0
        q=deque([2*u])
        while q:
            s=q.popleft()
            if s==2*u+1:
                return dist[s]
            for v in expanded[s//2]:
                t=2*v+1-s%2
                if dist[t]<0:
                    dist[t]=dist[s]+1; q.append(t)
        return 999
    return tuple(palette[:12]),n,min(map(bfs,range(n)))

for f in faces:
    eq,be = equalities(f)
    seen=set()
    rejected=0
    girths=Counter()
    den=Counter()
    while len(seen)<96:
        a,b = rng.choice(caps),rng.choice(caps)
        es = []
        for j,(face,lengths) in enumerate(((F,a),(f,b))):
            vs = list(face)+list(range(6+3*j,9+3*j))
            es.extend((vs[u],vs[v],l) for (u,v),l in zip(P,lengths))
        d=cover(es)
        if og(d)<9:
            rejected+=1
            continue
        L=[0]*12
        for k in rng.sample(range(12),12):
            i,j=E[k]
            parity=rng.randrange(2)
            L[k]=max(1 if parity else 2,9-int(d[2*i,2*j+1-parity]))
            assert L[k]%2==parity
            es.append((i,j,L[k]))
            d=cover(es)
        g=og(d)
        assert g>=9
        instance=(tuple(L),a,b)
        if instance in seen:
            continue
        seen.add(instance); girths[g]+=1
        den[lp(eq,be,instance)]+=1
        if len(seen)==1:
            masks,n,expanded_g=explicit(es)
            assert expanded_g==g
            print("direct expanded witness",f,"lengths (center,cap1,cap2)",instance,
                  "terminal 7-bit masks",masks,"vertices",n,"odd girth",g,flush=True)
    print("face",f,"distinct ordinary graphs tested (labeled length vectors)",len(seen),
          "cap draws rejected before center insertion",rejected,
          "full odd girths",sorted(girths.items()),
          "exact LP certificates",sum(den.values()),flush=True)
```
