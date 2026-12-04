```python
from pathlib import Path
import tempfile, pickle, sys
from collections import Counter
import numpy as np

work = Path(tempfile.mkdtemp(prefix="fx16_psd_", dir="."))
print("workspace", work, flush=True)
src = r'''
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod

X = ((), (5,), (4,2), (3,3), (3,2,2), (2,2,2,2))
Q = ((4,), (3,2), (2,2,2))
n = 16

@cache
def segments(c):
    return tuple((sum(c[:i]), a) for i,a in enumerate(c))

def canon(c,w):
    out = []
    for j,a in segments(c):
        u = w[j:j+a]
        out.append(min(u[i:]+u[:i] for i in range(a)))
    j = 0
    ans = b''
    while j<len(c):
        k=j+1
        while k<len(c) and c[k]==c[j]:
            k+=1
        ans += b''.join(sorted(out[j:k]))
        j=k
    return ans

@cache
def generators(c):
    k=sum(c)
    gens=[]
    for i,(j,a) in enumerate(segments(c)):
        p=list(range(k+1))
        p[1+j:1+j+a]=list(range(j+2,j+a+1))+[j+1]
        gens.append(bytes(p+list(range(k+1,256))))
        if i and c[i-1]==a:
            p=list(range(256))
            for h in range(a):
                x=j+h+1
                p[x],p[x-a]=p[x-a],p[x]
            gens.append(bytes(p))
    return gens

def central(c):
    return prod(a**v*factorial(v) for a,v in Counter(c).items())

def classsize(c):
    return factorial(n)//factorial(n-sum(c))//central(c)

def build(types):
    reps=[]
    look={}
    for c,d in types:
        V={}
        roots=[bytes(sum(c))]
        start=len(reps)
        while roots:
            nextroots=set()
            for u in sorted(roots):
                if u in V:
                    continue
                i=len(reps)
                reps.append((c,d,u))
                todo=[u]
                V[u]=i
                while todo:
                    z=todo.pop()
                    for g in generators(d):
                        v=canon(c,z.translate(g))
                        if v not in V:
                            V[v]=i
                            todo.append(v)
                for j,t in enumerate(u):
                    if t: continue
                    for a in range(1,sum(d)+1):
                        if a not in u:
                            nextroots.add(canon(c,u[:j]+bytes([a])+u[j+1:]))
            roots=nextroots
        look[c,d]=V
    return reps,look

def cycles(p):
    seen=set()
    out=[]
    for i in range(len(p)):
        if i in seen: continue
        x=i
        c=[]
        while x not in seen:
            seen.add(x)
            c.append(x)
            x=p[x]
        if len(c)>1: out.append(tuple(c))
    return tuple(sorted(out,key=lambda a:(-len(a),a)))

def form(c,s):
    p=list(range(n))
    for j,a in segments(c):
        for i in range(a):
            p[s[j+i]]=s[j+(i+1)%a]
    return tuple(p)

def realize(rep):
    c,d,u=rep
    k=sum(c)
    s=[None]*sum(d)
    for i,t in enumerate(u):
        if t: s[t-1]=i
    j=k
    for i in range(len(s)):
        if s[i] is None: s[i]=j; j+=1
    assert j<=n
    return form(c,range(k)),form(d,s)

def desc(p):
    cyc=cycles(p)
    return tuple(map(len,cyc)),sum(cyc,())

def lookup(L,e,f):
    c,s=e
    d,v=f
    where={j:i+1 for i,j in enumerate(v)}
    return L[c,d][canon(c,bytes(where.get(j,0) for j in s))]

def inverse(x):
    p=list(x)
    for i,j in enumerate(x): p[j]=i
    return tuple(p)

def mul(x,y):
    return tuple(y[i] for i in x)

def neighbors(x):
    for i,j in combinations(range(n),2):
        p=list(x)
        p[i],p[j]=p[j],p[i]
        yield tuple(p)
'''
with (work/"model.py").open("x") as f: f.write(src)
sys.path.insert(0,str(work))
from model import *

reps,L=build((c,d) for c in X for d in X)
qreps,_=build((c,d) for c in X for d in Q)
assert (len(reps),len(qreps))==(3133,772)
rev=[]; root=[]; diff=[]; sub=[]; sz=[]
for c,d,u in reps:
    e,f=realize((c,d,u))
    E,F=desc(e),desc(f)
    i=len(rev)
    assert lookup(L,E,F)==i
    rev.append(lookup(L,F,E))
    ei=inverse(e)
    h=desc(mul(f,ei))
    diff.append(h[0])
    root.append(lookup(L,desc(ei),h) if h[0] in X else -1)
    active=[j for j,t in enumerate(u) if t]
    a=Counter()
    for b in range(1<<len(active)):
        z=bytearray(len(u))
        for t,j in enumerate(active):
            if b>>t&1: z[j]=u[j]
        a[L[c,d][canon(c,bytes(z))]]+=1
    assert a[i]==1
    sub.append(dict(a))
    # Number of distinct raw partial bijections in this orbit.
    # Given e, the number of relabelings of e carrying u to its
    # left-canonical form is its stabilizer on the zero-only cycles.
    empty=tuple(v for j,v in segments(c) if not any(u[j:j+v]))
    sz.append(central(c)//central(empty))
freq=Counter(i for V in L.values() for i in V.values())
sz=[s*freq[i] for i,s in enumerate(sz)]
from math import comb
for c in X:
    for d in X:
        counts=Counter()
        for i,(cc,dd,u) in enumerate(reps):
            if (cc,dd)==(c,d): counts[sum(t!=0 for t in u)]+=sz[i]
        for r,v in counts.items():
            assert v==comb(sum(c),r)*comb(sum(d),r)*factorial(r)

cov=[]
for z in qreps:
    e,q=realize(z)
    E=desc(e)
    row=Counter()
    for f in neighbors(q):
        F=desc(f)
        if F[0] in X: row[lookup(L,E,F)]+=1
        else: assert sum(a-1 for a in F[0])==2
    cov.append((X.index(E[0]),dict(row)))

par=list(range(len(reps)))
def find(i):
    while i!=par[i]:
        par[i]=par[par[i]]; i=par[i]
    return i
def union(i,j):
    i,j=find(i),find(j)
    par[max(i,j)]=min(i,j)
for i,j in enumerate(rev): union(i,j)
for i,j in enumerate(root):
    if j>=0: union(i,j)
grp=[find(i) for i in range(len(reps))]
conf={grp[i] for i,v in enumerate(diff) if sum(a-1 for a in v)==2}
print("triple orbits, conflict orbits, nonconflict orbits",
      len(set(grp)), len(conf),len(set(grp)-conf))
print("distinct reduction terms",sum(map(len,sub)),
      "coverage terms",sum(len(v) for _,v in cov))
print("number of difference classes",len(set(diff)),"partial-matching counts by rank",
      sorted(Counter(sum(t!=0 for t in u) for _,_,u in reps).items()))
with (work/"orbits.pkl").open("xb") as f:
    pickle.dump((reps,rev,root,diff,sub,sz,cov,grp,conf),f)
print("saved orbit system",flush=True)
```
