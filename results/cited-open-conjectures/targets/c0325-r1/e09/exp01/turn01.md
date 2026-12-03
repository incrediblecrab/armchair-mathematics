```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path
from pysat.solvers import Solver

# Look for a supplied catalogue only in the task directory.
print("local catalogue candidates:", sorted({p.name for pat in
      ("*grun*", "*gruen*", "*simplic*", "*catalog*", "*arrangement*", "A(*")
      for p in Path.cwd().glob(pat)}))

# Exact projective arithmetic in Z[phi], phi^2=phi+1; the rational
# arrangements use the same representation with second coefficient zero.
Z = (0, 0)
def mul(x,y):
    a,b=x; c,d=y
    return (a*c+b*d, a*d+b*c+b*d)
def sub(x,y):
    return (x[0]-y[0],x[1]-y[1])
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

def flats(A):
    D=defaultdict(set)
    for i,j in combinations(range(len(A)),2):
        v=cross(A[i],A[j])
        assert v is not None
        D[v].update((i,j))
    return [frozenset(s) for s in D.values()]

def roots_E(r):
    # Chain 0,...,r-2, with node r-1 attached at 2.
    edges=[(i,i+1) for i in range(r-2)]+[(2,r-1)]
    adj=[[v if u==i else u for u,v in edges if i in (u,v)] for i in range(r)]
    roots={tuple(int(k==i) for k in range(r)) for i in range(r)}
    todo=list(roots)
    while todo:
        a=todo.pop()
        for i in range(r):
            b=list(a); b[i]=sum(a[j] for j in adj[i])-a[i]
            b=tuple(b)
            if min(b)>=0 and b not in roots:
                roots.add(b); todo.append(b)
    assert len(roots)=={6:36,7:63,8:120}[r]
    return roots

def H4_restriction():
    # Project the 120 roots (scaled by 2) onto the mirror x0=0.
    I=(1,0); T=(0,1); U=(-1,1)
    roots=set()
    for i,s in product(range(4),(-2,2)):
        roots.add(tuple((s,0) if j==i else Z for j in range(4)))
    roots.update(tuple((s,0) for s in w) for w in product((-1,1),repeat=4))
    for p in permutations(range(4)):
        if sum(i>j for i,j in combinations(p,2))%2: continue
        for signs in product((-1,1),repeat=3):
            v=[Z]+[(a*s,b*s) for (a,b),s in zip((I,T,U),signs)]
            roots.add(tuple(v[i] for i in p))
    assert len(roots)==120
    return tuple(sorted({canon(v[1:]) for v in roots}-{None}))

def nice_for_singleton(F,n,p):
    # Lines through p force equality of every other color on that line.
    var={}
    for L in F:
        if p in L:
            v=len(set(var.values()))+1
            var.update((i,v) for i in L if i!=p)
    assert len(var)==n-1
    C=[[var[i] for i in sorted(L)] for L in F if p not in L]
    assert all(len(set(c))==len(c) for c in C)
    with Solver(name='g3') as S:
        S.add_clause([1])  # exchange of the two nonsingleton parts
        for c in C:
            if len(c)==2:
                S.add_clause(c); S.add_clause([-i for i in c])
        if not S.solve(): return "ordinary-UNSAT",None
        for c in C:
            if len(c)<=2: continue
            S.add_clause(c); S.add_clause([-i for i in c])
            for q in combinations(c,4):
                for pair in combinations(q,2):
                    S.add_clause([-i if i in pair else i for i in q])
        if not S.solve(): return "full-UNSAT",None
        M=set(S.get_model())
        R=frozenset(i for i,v in var.items() if v in M)
        B=frozenset(set(var)-R)
        assert all((len(L&R)==0 or len(L&B)==0) if p in L
                   else min(len(L&R),len(L&B))==1 for L in F)
        return "nice",(p,sorted(R),sorted(B))

sources=defaultdict(list)
for r in (6,7,8):
    E=roots_E(r)
    sizes=Counter()
    for J in combinations(range(r),3):
        A=tuple(sorted({canon(tuple((a[j],0) for j in J)) for a in E}-{None}))
        sizes[len(A)]+=1
        if 20<=len(A)<=31: sources[A].append(("E"+str(r),J))
    print("E",r,"coordinate triples by arrangement size:",sorted(sizes.items()))
H=H4_restriction()
print("H4 mirror restriction size:",len(H))
if 20<=len(H)<=31: sources[H].append(("H4","x0=0"))

rows=defaultdict(list)
for A,labels in sources.items():
    n=len(A); F=flats(A)
    h=Counter(map(len,F)); w=sum((m-1)*k for m,k in h.items())
    assert sum(m*(m-1)*k//2 for m,k in h.items())==n*(n-1)//2
    sim=sum((3-m)*k for m,k in h.items())==3
    d=(n-1)**2-4*(w-n+1)
    ab=None
    if d>=0 and isqrt(d)**2==d and (n-1-isqrt(d))%2==0:
        ab=((n-1-isqrt(d))//2,(n-1+isqrt(d))//2)
    mod=sum(all(L&M for M in F) for L in F)
    counts=Counter(); witness=None
    if sim and ab and min(ab)>=7 and not mod:
        for p in range(n):
            key,cert=nice_for_singleton(F,n,p)
            counts[key]+=1
            if cert is not None:
                assert sorted(map(len,cert[1:]))==list(ab)
                witness=cert
    key=(n,tuple(sorted(h.items())),ab,sim,mod,tuple(sorted(counts.items())))
    rows[key].extend(labels)
    if witness: print("NICE SURVIVOR:",labels[0],"partition:",witness)
for key,labels in sorted(rows.items(),key=lambda x:repr(x[0])):
    print("n, multiplicities, (a,b), simplicial, #modular, singleton outcomes:",
          key,"first source:",labels[0],"#source triples:",len(labels))
```
