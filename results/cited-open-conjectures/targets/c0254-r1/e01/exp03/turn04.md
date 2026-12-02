```python
from itertools import product
import numpy as np

O = [(i,(i+1)%5) for i in range(5)]
I = [(5+i,5+(i+2)%5) for i in range(5)]

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def setup(F):
    F = tuple(F)
    E = O + I + [(i,5+i) for i in range(5) if i not in F]
    eb = [(1<<u)|(1<<v) for u,v in E]
    h = 1<<len(F)
    n = h*h
    g = h-1
    ports = tuple(5+i for i in F) + F
    costs = [sum(1<<ports[j] for j in bits(z)) for z in range(n)]
    allow = [sum(1<<z for z,d in enumerate(costs) if not d&u) for u in range(1024)]
    spins = []
    for c in range(1024):
        a,b = (sum(((c>>(i+offset))&1)<<j for j,i in enumerate(F)) for offset in (0,5))
        same = sum(1<<j for j,(u,v) in enumerate(E) if not (((c>>u)^(c>>v))&1))
        pairs = [((b^g^(z%h))+h*b, a+h*(a^g^(z//h))) for z in range(n)]
        spins.append((same,1<<c.bit_count(),pairs))
    def table(mask):
        T = [[0]*n for _ in range(n)]
        for same,w,pairs in spins:
            busy = 0
            for j in bits(same & ~mask):
                if busy & eb[j]:
                    break
                busy |= eb[j]
            else:
                used = {busy}
                for j in bits(mask & ~same):
                    u,v = E[j]
                    used = {d|t for d in used for t in (1<<u,1<<v) if not d&t}
                    if not used:
                        break
                ok = 0
                for d in used:
                    ok |= allow[d]
                for z in bits(ok):
                    x,y = pairs[z]
                    T[x][y] |= w
        return np.array(T,dtype=np.uint16)
    pre = []
    for f in range(h):
        groups = [[] for _ in range(n)]
        for old in range(n):
            a,t = old%h,old//h
            for b in range(h):
                if ((b^t)&(g^f)) or (f & ~(a^t) & ~(b^t)):
                    continue
                groups[(a&(g^f))+(t&f)+h*b].append(old)
        m = max(map(len,groups))
        pre.append(np.array([row+[row[0]]*(m-len(row)) for row in groups]))
    return table,pre

def certs(A,B,bases):
    n = A.shape[0]
    def paths(T):
        one,two = {},{}
        for x,y in product(range(n),repeat=2):
            for k in bits(int(T[x,y])):
                one[x,y,2*k-10] = (x,2*k-10,y)
        adj = [[] for _ in range(n)]
        for x,y,d in one:
            adj[x].append((y,d))
        for x,m,d in one:
            for y,e in adj[m]:
                key = (x,y,d+e)
                path = (x,d,m,e,y)
                if key not in two or (m!=x and m!=y,path) < (two[key][2] not in (x,y),two[key]):
                    two[key] = path
        return [{(x,x,0):(x,) for x in range(n)},one,two]
    a,b = paths(A),paths(B)
    for r,s in bases:
        best = {}
        for (x,y,d),path in a[r].items():
            if r and (x,x,0) not in a[2]:
                continue
            if s and (y,y,0) not in b[2]:
                continue
            for z in (-2,0,2):
                ret = b[s].get((y,x,z-d))
                if ret is None:
                    continue
                ap = a[2][x,x,0] if r else ()
                bp = b[2][y,y,0] if s else ()
                paths4 = (path,ret,ap,bp)
                states = {j for walk in paths4 for j in walk[::2]}
                rank = (len(states),sum(abs(j) for walk in paths4 for j in walk[1::2]),paths4)
                if z not in best or rank < best[z]:
                    best[z] = rank
        # A walk is (source, D1, state1, D2, state2, ...).
        print("base", (r,s), "certified D", sorted(best),
              "walks (A,B,A-pump,B-pump) for smallest |D|:",
              best[min(best,key=abs)][-1] if best else None)

table,_ = setup((0,2))
print("two spokes, fixed pair including zero-run boundaries")
certs(table(31),table(31<<5),[(1,2),(2,1),(0,1),(1,0)])

table,pre = setup((0,1,2))
P = table(0)
C = np.full((64,64),2047,dtype=np.uint16)
for extra in range(128):
    T = table(31+(extra<<5))
    for ix in pre:
        C &= np.bitwise_or.reduce(T[:,ix],axis=2)
print("three spokes: number of (source,destination,D) arcs common to all 1024 masks:",
      sum(int(w).bit_count() for w in C.flat))
print("Testing mask-independent boundary walks (internal spins may depend on the mask)")
certs(P,C,[(1,1),(1,2),(2,1),(2,2),(0,1),(0,2),(1,0),(2,0)])
```
