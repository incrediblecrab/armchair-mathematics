```python
from pathlib import Path
import sys
sys.path.insert(0, str(Path.cwd()))
p = Path("rootmom16.py")
if not p.exists():
    p.write_text(r'''
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import math
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

N=16
I=tuple(range(N))
shapes={0:(),4:(4,),5:(5,),6:(4,2)}
@lru_cache(None)
def rotations(k):
    groups=[]; j=0
    for s in shapes[k]:
        v=list(range(j,j+s)); j+=s
        groups.append([tuple(v[i:]+v[:i]) for i in range(s)])
    return [sum(c,()) for c in product(*groups)]
def patterns(h,k):
    for r in range(min(h,k)+1):
        for pos in combinations(range(k),r):
            for lab in permutations(range(h),r):
                x=[9]*k
                for i,j in zip(pos,lab): x[i]=j
                yield tuple(x)
def actual(h,pat):
    j=iter(range(h,N))
    return tuple(next(j) if x==9 else x for x in pat)
def perm(k,lst):
    p=list(I); j=0
    for s in shapes[k]:
        c=lst[j:j+s]; j+=s
        for a,b in zip(c,c[1:]+c[:1]): p[a]=b
    return tuple(p)
def inv(p):
    z=list(I)
    for i,j in enumerate(p): z[j]=i
    return tuple(z)
def mul(p,q): return tuple(q[i] for i in p)
def desc(p):
    seen=set(); cycles=[]
    for i in range(N):
        if i not in seen and p[i]!=i:
            c=[]; j=i
            while j not in seen:
                c.append(j); seen.add(j); j=p[j]
            cycles.append(tuple(c))
    cycles.sort(key=lambda c:(-len(c),c))
    return tuple(map(len,cycles)),sum(cycles,())
lookup={}; reps={}
def make(h,k):
    d={}; rr=[]
    for x in patterns(h,k):
        if x in d: continue
        idx=len(rr); rr.append(actual(h,x))
        for a in rotations(h):
            y=tuple(9 if v==9 else a[v] for v in x)
            for b in rotations(k): d[tuple(y[i] for i in b)]=idx
    reps[h,k]=rr; lookup[h,k]=d
for h in (0,4,5,6):
    for k in (0,4,5,6): make(h,k)
def orb(h,a,k,b):
    f={v:i for i,v in enumerate(a)}
    return lookup[h,k][tuple(f.get(v,9) for v in b)]
K=(0,5,6)
nodes=[(h,k,i) for h in K for k in K for i in range(len(reps[h,k]))]
ZERO=(-1,-1,-1)
par={v:v for v in nodes+[ZERO]}
def find(x):
    while x!=par[x]:
        par[x]=par[par[x]]; x=par[x]
    return x
def unite(x,y):
    x=find(x); y=find(y)
    if x!=y: par[max(x,y)]=min(x,y)
def node(h,a,k,b): return h,k,orb(h,a,k,b)
for v in nodes:
    h,k,i=v; a=tuple(range(h)); b=reps[h,k][i]
    unite(v,node(k,b,h,a))
    p=perm(h,a); r=inv(p); q=perm(k,b)
    typ,c=desc(mul(r,q))
    if typ in ((3,),(2,2)): unite(v,ZERO)
    elif typ in ((),(5,),(4,2)):
        u=next(u for u in K if shapes[u]==typ)
        unite(v,node(h,desc(r)[1],u,c))
free=sorted(set(find(v) for v in nodes)-{find(ZERO)})
vid={u:i for i,u in enumerate(free)}
def var(h,a,k,b): return vid.get(find(node(h,a,k,b)),-1)
marg={k:var(0,(),k,tuple(range(k))) for k in K}
D=len(free)
eqs=[]; rhs=[]
def eq(c,d):
    eqs.append(Counter({i:w for i,w in c.items() if i>=0 and w})); rhs.append(d)
eq({marg[0]:1},1)
for h in K:
    a=tuple(range(h))
    for ql in reps[h,4]:
        q=perm(4,ql); c=Counter()
        for u,v in combinations(range(N),2):
            z=list(q); z[u],z[v]=z[v],z[u]
            t,l=desc(z)
            if t in ((5,),(4,2)):
                c[var(h,a,len(l),l)]+=1
        c[marg[h]]-=1; eq(c,0)
def sparse(rows,n):
    ijv=[(r,j,v) for r,row in enumerate(rows) for j,v in row.items()]
    if not ijv: return coo_matrix((len(rows),n)).tocsr()
    i,j,v=zip(*ijv); return coo_matrix((v,(i,j)),shape=(len(rows),n)).tocsr()
A=sparse(eqs,D)
def lp(c=None,**kw):
    return linprog(np.zeros(D) if c is None else c,A_eq=A,b_eq=rhs,method='highs',**kw)
''')
import rootmom16 as m
print("pair orbits", {(a,b):len(m.reps[a,b]) for a in m.K for b in m.K})
print("4-cycle row orbits", [len(m.reps[a,4]) for a in m.K],
      "stabilizer orbit counts", [len(m.reps[4,b]) for b in m.K])
print("variables, equation shape, nnz, marginals", m.D, m.A.shape, m.A.nnz, m.marg)
from fractions import Fraction
for sign in [1,-1]:
    c=m.np.zeros(m.D); c[m.marg[5]]=sign
    r=m.lp(c)
    print("LP",r.message)
    if r.x is not None:
        x=[Fraction(float(v)).limit_denominator(10**7) for v in r.x]
        valid=min(x)>=0 and all(sum(v*x[j] for j,v in row.items())==b for row,b in zip(m.eqs,m.rhs))
        print("marginals", [str(x[m.marg[k]]) for k in m.K], "exact primal verified",valid)
```

