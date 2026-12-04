```python
import os, tempfile, time
work = tempfile.mkdtemp(prefix="seamtrace-")
os.chdir(work)
src = r'''
from functools import lru_cache
from itertools import product, combinations

@lru_cache(None)
def disks(b,i):
    # Outer vertices 0,...,b-1 in order. Peel the triangle at (b-1,0).
    # A two-vertex interval represents a single edge.
    if b==2:
        return ((),) if i==0 else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for L in disks(j+1,h):
                left=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in L)
                for R in disks(b-j,i-h):
                    right=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in R)
                    out.append(((0,j,b-1),)+left+right)
    if i:
        for D in disks(b+1,i-1):
            if not any(0 in f and b-1 in f for f in D):
                out.append(((0,b-1,b),)+D)
    return tuple(out)

def norm(s):
    dic={}
    return tuple(dic.setdefault(c,len(dic)) for c in s)

def traces(k):
    cur=[(0,)]
    for _ in range(k-1):
        cur=[s+(x,) for s in cur for x in range(min(3,max(s)+1)+1) if x!=s[-1]]
    return cur

@lru_cache(None)
def partitions(groups):
    # Runs of adjacent path vertices in one two-color group must be connected.
    runs=[]
    for j,g in enumerate(groups):
        if j==0 or g!=groups[j-1]: runs.append([])
        runs[-1].append(j)
    m=len(runs)
    def rec(p):
        j=len(p)
        if j==m:
            yield tuple(tuple(x for a in range(m) if p[a]==z for x in runs[a])
                        for z in range(max(p)+1))
            return
        for z in range(max(p,default=-1)+2):
            if z in p:
                if groups[runs[p.index(z)][0]]!=groups[runs[j][0]]: continue
                # A,B,A,B ending in z is the only possible new crossing.
                a=p.index(z)
                if any(p[b]!=z and p[b] in p[:a] for b in range(a+1,j)): continue
            yield from rec(p+[z])
    # Use a direct crossing check as well: the first occurrence of z
    # alone does not detect every crossing with a later occurrence of z.
    def ok(B):
        lab={v:z for z,T in enumerate(B) for v in T}
        return not any(lab[a]==lab[c]!=lab[b]==lab[d]
                       for a,b,c,d in combinations(range(len(groups)),4))
    return tuple(B for B in rec([]) if ok(B))

class Kempe:
    def __init__(self,k):
        self.T=traces(k)
        self.idx={s:i for i,s in enumerate(self.T)}
        self.full=(1<<len(self.T))-1
        self.rules=[]
        for s in self.T:
            row=[]
            for d in (1,2,3):
                groups=tuple(min(c,c^d) for c in s)
                opts=set()
                for B in partitions(groups):
                    states=[s]
                    for U in B:
                        states+= [tuple(c^d if j in U else c for j,c in enumerate(w))
                                  for w in states]
                    opts.add(sum(1<<j for j in {self.idx[norm(w)] for w in states}))
                mins=[]
                for x in sorted(opts,key=int.bit_count):
                    if not any(a&x==a for a in mins): mins.append(x)
                row.append(tuple(mins))
            self.rules.append(row)
        self.cache={0:0}

    def prune(self,r):
        hist=[]
        while r not in self.cache:
            hist.append(r)
            new=0
            bits=r
            while bits:
                bit=bits&-bits
                bits-=bit
                if all(any(o&r==o for o in opts) for opts in self.rules[bit.bit_length()-1]):
                    new|=bit
            if new==r: break
            r=new
        r=self.cache.get(r,r)
        for x in hist: self.cache[x]=r
        return r

def propermask(D,n,K):
    adj=[set() for _ in range(n)]
    for f in D:
        for u,v in combinations(f,2):
            adj[u].add(v); adj[v].add(u)
    k=len(K.T[0])
    c=[-1]*n
    later=sorted(range(k,n), key=lambda v:-len(adj[v]))
    def extend(i):
        if i==len(later): return True
        v=later[i]
        forbid={c[w] for w in adj[v]}
        for x in range(4):
            if x not in forbid:
                c[v]=x
                if extend(i+1):
                    c[v]=-1
                    return True
                c[v]=-1
        return False
    r=0
    for j,t in enumerate(K.T):
        c[:k]=t
        if all(c[v]!=c[w] for v in range(k) for w in adj[v] if w<v) and extend(0):
            r|=1<<j
    return r
'''
with open("engine.py","x") as f: f.write(src)
from engine import *
import pickle
print("WORK",work,flush=True)
for k in range(4,9):
    start=time.monotonic()
    K=Kempe(k)
    P={propermask(D,k,K) for D in disks(k,0)}
    assert all(S and K.prune(S)==S for S in P)
    R={K.full^S for S in P}
    H={K.prune(r) for r in R}
    assert not any(t&s==t for s in H for t in P)
    with open(f"K{k}.p","xb") as f: pickle.dump(K,f)
    print("path vertices, trace orbits, rooted polygons, distinct cap sets, "
          "nonempty joint-Kempe fixed points among complements, max survivor size, seconds:",
          k,len(K.T),len(disks(k,0)),len(P),sum(bool(s) for s in H),
          max(s.bit_count() for s in H),round(time.monotonic()-start,2),flush=True)
```
