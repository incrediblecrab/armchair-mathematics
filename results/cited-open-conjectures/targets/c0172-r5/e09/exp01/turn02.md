```python
import os, sys, tempfile, time
work = tempfile.mkdtemp(prefix="seamtrace-")
print("WORK", work, flush=True)
sys.path.insert(0, work)
src = r'''
from functools import lru_cache
from itertools import combinations, product
import numpy as np

@lru_cache(None)
def disks(b,i):
    # Root edge (b-1,0); boundary labels in cyclic order.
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
    d={}
    return tuple(d.setdefault(c,len(d)) for c in s)

def traces(k):
    cur=[(0,)]
    for _ in range(k-1):
        cur=[s+(x,) for s in cur for x in range(min(3,max(s)+1)+1) if x!=s[-1]]
    return cur

@lru_cache(None)
def maxparts(groups):
    runs=[]
    for j,g in enumerate(groups):
        if j==0 or g!=groups[j-1]: runs.append([])
        runs[-1].append(j)
    m=len(runs)
    quads=list(combinations(range(m),4))
    def nc(p):
        return not any(p[a]==p[c]!=p[b]==p[d] for a,b,c,d in quads)
    def rec(p):
        j=len(p)
        if j<m:
            for z in range(max(p,default=-1)+2):
                if z not in p or groups[runs[p.index(z)][0]]==groups[runs[j][0]]:
                    yield from rec(p+(z,))
        elif nc(p):
            first=[p.index(z) for z in range(max(p)+1)]
            for a,b in combinations(range(len(first)),2):
                if groups[runs[first[a]][0]]==groups[runs[first[b]][0]]:
                    if nc(tuple(a if z==b else z for z in p)): return
            yield tuple(tuple(x for j in range(m) if p[j]==z for x in runs[j])
                        for z in range(len(first)))
    return tuple(rec(()))

class Kempe:
    def __init__(self,k):
        self.T=traces(k)
        self.idx={s:i for i,s in enumerate(self.T)}
        self.full=(1<<len(self.T))-1
        self.rules=[]
        for s in self.T:
            row=[]
            for d in (1,2,3):
                # The two complementary color pairs have disjoint components;
                # their JOINT terminal partition is noncrossing.
                groups=tuple(int(min(c,c^d)!=0) for c in s)
                opts=set()
                for B in maxparts(groups):
                    states=[s]
                    for U in B:
                        states += [tuple(c^d if j in U else c for j,c in enumerate(w))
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

def pack(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")

class Universe:
    # Each trace has one consecutive block of all 4^(n-k) off-path assignments.
    def __init__(self,K,n):
        self.K=K
        T=np.asarray(K.T,dtype=np.uint8)
        self.k=k=T.shape[1]
        self.block=h=4**(n-k)
        self.nt=len(T)
        self.size=self.nt*h
        self.ones=(1<<self.size)-1
        self.colors=[]
        for v in range(n):
            if v<k:
                x=np.repeat(T[:,v],h)
            else:
                x=np.tile((np.arange(h,dtype=np.uint64)//(4**(v-k))%4).astype(np.uint8),self.nt)
            self.colors.append(tuple(pack(x==j) for j in range(4)))
        self.eqs={}
        self.tris={}
        self.goods={}

    def eq(self,u,v):
        key=tuple(sorted((u,v)))
        if key not in self.eqs:
            self.eqs[key]=sum(x&y for x,y in zip(self.colors[u],self.colors[v]))
        return self.eqs[key]

    def tri(self,f):
        f=tuple(sorted(f))
        if f not in self.tris:
            a,b,c=f
            self.tris[f]=self.ones^(self.eq(a,b)|self.eq(a,c)|self.eq(b,c))
        return self.tris[f]

    def good(self,vs):
        vs=tuple(sorted(vs))
        if vs not in self.goods:
            if len(vs)<=1: g=self.ones
            elif len(vs)==2: g=self.ones^self.eq(*vs)
            else:
                g=0
                for f in combinations(vs,3): g|=self.tri(f)
            self.goods[vs]=g
        return self.goods[vs]

    def project(self,w):
        if not w or self.block==1: return w
        if w==self.ones: return self.K.full
        h=self.block
        raw=np.frombuffer(w.to_bytes((self.size+7)//8,"little"),dtype=np.uint8)
        if h==4:
            z=np.empty(len(raw)*2,dtype=np.uint8)
            z[::2]=raw&15; z[1::2]=raw>>4
            return pack(z[:self.nt]!=0)
        return pack(raw.reshape(self.nt,h//8).any(axis=1))

class Side:
    def __init__(self,D,U):
        self.U=U
        self.tr=[U.tri(f) for f in D]
        n=len(U.colors)
        adj=[set() for _ in range(n)]
        inc=[0]*n
        for j,f in enumerate(D):
            for v in f:
                inc[v]|=1<<j
                adj[v].update(w for w in f if v!=w)
        self.guards=[(inc[v],U.good(adj[v])) for v in range(U.k,n)]
        self.chords=frozenset((v,w) for v in range(U.k) for w in adj[v] if v+1<w<U.k)

    def rejected(self,M):
        w=self.U.ones
        b=M
        while b:
            x=b&-b; b-=x
            w&=self.tr[x.bit_length()-1]
        for inc,g in self.guards:
            if not inc&M: w&=g
        return self.U.K.full^self.U.project(w)

    def cap(self):
        w=self.U.ones
        for f in self.tr: w&=f
        return self.U.project(w)
'''
with open(os.path.join(work,"engine.py"),"x") as f: f.write(src)
from engine import *
import pickle
for k in range(4,9):
    t=time.monotonic()
    K=Kempe(k)
    U=Universe(K,k)
    caps={Side(D,U).cap() for D in disks(k,0)}
    assert all(S and K.prune(S)==S for S in caps)
    H={K.prune(K.full^S) for S in caps}
    assert not any(C&H0==C for H0 in H for C in caps)
    with open(os.path.join(work,f"K{k}.p"),"xb") as f: pickle.dump(K,f)
    # First nontrivial partially marked side: wheel, one vertex off P.
    wheel=tuple((j,(j+1)%k,k) for j in range(k))
    W=Side(wheel,Universe(K,k+1))
    R=[W.rejected(m) for m in range(1<<k)]
    F=[K.prune(r) for r in R]
    print("k, trace orbits, polygon caps, cap signatures, wheel markings, nonempty R, "
          "nonempty fixed point, polygon-cap inclusions, seconds:",
          k,len(K.T),len(disks(k,0)),len(caps),len(R),sum(map(bool,R)),sum(map(bool,F)),
          sum(C&x==C for x in F for C in caps),round(time.monotonic()-t,2),flush=True)
```
