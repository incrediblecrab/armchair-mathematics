```python
import os, tempfile, time
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="link_transfer_"))
print("workspace", wd, flush=True)
src = r'''
import itertools
from collections import deque
import numpy as np

def cap(m):
    return 15 if m.bit_count() >= 3 else m
def add(m,c):
    return cap(m | (1 << c))
def masks(c):
    return sorted({add(1 << c, d) for d in range(4)} | {15})

states = [(x,r,S,T) for x in range(4) for r in range(4)
          for S in masks(r) for T in masks(x)]
ind = {s:i for i,s in enumerate(states)}
n = len(states)

def action(p):
    pm = [sum(1 << p[c] for c in range(4) if (m >> c) & 1)
          for m in range(16)]
    return np.array([ind[p[x],p[r],pm[S],pm[T]] for x,r,S,T in states])
perms = list(itertools.permutations(range(4)))

class Sym:
    def __init__(self, pp):
        acts = [action(p) for p in pp]
        self.reps = []
        self.which = np.full(n,-1,dtype=int)
        self.inv = np.zeros((n,n),dtype=int)
        for i in range(n):
            if self.which[i] >= 0:
                continue
            j = len(self.reps)
            self.reps.append(i)
            for a in acts:
                h = a[i]
                if self.which[h] == -1:
                    self.which[h] = j
                    self.inv[h] = np.argsort(a)
        self.reps = np.array(self.reps)
    def pack(self, mat):
        return np.packbits(mat[self.reps], axis=1, bitorder='little')
    def full(self, compact):
        rows = np.unpackbits(compact,axis=1,count=n,bitorder='little')
        return rows[self.which[:,None],self.inv]
    def left(self, mat):
        return [np.flatnonzero(mat[i]) for i in self.reps]
    def mul(self, left, fullpacked):
        return np.array([np.bitwise_or.reduce(fullpacked[t],axis=0)
                         for t in left])
sym = Sym(perms)

def basic():
    C,R = (np.zeros((n,n),np.uint8) for _ in range(2))
    for i,(x,r,S,T) in enumerate(states):
        for z in range(4):
            if add(S,z) == 15:
                C[i,ind[z,r,add(1<<x,r),add(T,z)]] = 1
            if add(T,z) == 15:
                R[i,ind[x,z,add(S,z),add(1<<x,r)]] = 1
    return C,R
C,R = basic()
Id = np.eye(n,dtype=np.uint8)

def included(a,b):
    return not np.any(a & ~b)

# Minimal relations for all words, distinguished by capped rim progress.
# Each profile is a lower bound for one word, never a union over words.
def paths(letters, sym=sym, verbose=False):
    letters = [(nm,k,sym.left(z)) for nm,k,z in letters]
    start = sym.pack(Id)
    pools = [[] for _ in range(4)]
    pools[0].append((start,''))
    q = deque([(0,start,'')])
    processed = 0
    while q:
        k,a,w = q.popleft()
        if not any(t is a for t,_ in pools[k]):
            continue
        processed += 1
        if verbose and processed%1000 == 0:
            print("paths",processed,[len(t) for t in pools],flush=True)
        full = np.packbits(sym.full(a),axis=1,bitorder='little')
        for nm,inc,left in letters:
            h = min(3,k+inc)
            b = sym.mul(left,full)
            if any(included(t,b) for t,_ in pools[h]):
                continue
            ww = nm+w
            pools[h] = [(t,v) for t,v in pools[h] if not included(b,t)]
            pools[h].append((b,ww))
            q.append((h,b,ww))
    return pools,processed

# Enter a child across a core edge, suspend its parent's color and
# supply, traverse a path of fresh core vertices, then return to parent.
def wrap(a):
    rows = [np.flatnonzero(v) for v in sym.full(a)]
    out = np.zeros((len(sym.reps),n),dtype=np.uint8)
    for j,i in enumerate(sym.reps):
        x,r,S,T = states[i]
        for u in range(4):
            start = ind[u,r,add(1<<x,r),add(T,u)]
            saved = add(S,u)
            for end in rows[start]:
                v,s,U,V = states[end]
                if add(U,x) == 15:
                    out[j,ind[x,s,add(add(saved,v),s),add(V,x)]] = 1
    return sym.full(np.packbits(out,axis=1,bitorder='little'))

def commons(pools):
    return [np.bitwise_and.reduce([wrap(a) for a,_ in pools[k]],axis=0)
            for k in (1,2,3)]
'''
(wd/"transfer.py").write_text(src)
os.chdir(wd)
exec(src)
t = time.monotonic()
letters = [('C',0,C),('R',1,R)]
pools, num = paths(letters,verbose=True)
E = commons(pools)
print("active states, orbit reps",n,len(sym.reps))
print("bare internal path minima by rim progress", [len(p) for p in pools],
      "expanded",num)
print("common excursion relation sizes", [int(e.sum()) for e in E])
print("longest surviving representative", max(len(w) for p in pools for _,w in p))
np.savez("bare.npz", **{f"E{i+1}":e for i,e in enumerate(E)})
print("seconds",round(time.monotonic()-t,2))
```
