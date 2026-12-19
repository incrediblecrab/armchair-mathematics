```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
from collections import Counter
import time
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(g,m):
    return tuple(a | (((m>>i)&1)<<len(g)) for i,a in enumerate(g)) + (m,)

edges5 = list(combinations(range(5),2))
bad = {}
for path in permutations(range(6)):
    if path[0] > path[-1]:
        continue
    e = {tuple(sorted(t)) for t in zip(path,path[1:])}
    key = sum(1<<j for j,t in enumerate(edges5) if t in e)
    bad.setdefault(key,set()).add(sum(1<<i for i in range(5) if (i,5) in e))

@cache
def col(n,i):
    return sum(1<<m for m in range(1<<n) if (m>>i)&1)

@cache
def ban(n,s,key):
    z = 0
    for p in bad.get(key,()):
        b = (1<<(1<<n))-1
        for i,k in enumerate(s):
            b &= col(n,k) if (p>>i)&1 else ~col(n,k)
        z |= b
    return z

@cache
def ext(g):
    if not g:
        return 1
    n = len(g)
    k = n-1
    old = ext(tuple(x & ((1<<k)-1) for x in g[:-1]))
    a = old | (old << (1<<k))
    for f in combinations(range(k),4):
        s = f+(k,)
        key = sum(((g[s[i]]>>s[j])&1)<<l for l,(i,j) in enumerate(edges5))
        a &= ~ban(n,s,key)
    return a

@cache
def coords(n):
    cs = list(combinations_with_replacement(range(n),3))
    ix = {c:j for j,c in enumerate(cs)}
    dm = np.array([sum(1<<x for x in set(c)) for c in cs],dtype=np.intp)
    cub = np.array([ix[tuple(sorted(t))] for t in product(range(n),repeat=3)]).reshape((n,)*3)
    return cs,ix,dm,cub,tuple(np.array(cs).T)

class Board:
    def __init__(self,g):
        self.g = g
        n = self.n = len(g)
        self.cs,self.ix,self.dm,self.cub,self.uncub = coords(n)
        self.cl = tuple(a | (1<<i) for i,a in enumerate(g))
        self.nb = np.zeros(1<<n,dtype=np.uint16)
        for i,a in enumerate(self.cl):
            h = 1<<i
            self.nb[h:2*h] = self.nb[:h] | a
        self.safe = ((1<<n)-1) ^ self.nb[self.dm]
        self.block = np.array([[0 if (a>>i)&1 else 65535 for i in range(n)]
                               for a in self.cl],dtype=np.uint16)[:,:,None,None]
        self.types = np.fromiter(bits(ext(g)),dtype=np.intp)
    def exits(self,types):
        u = np.zeros(1<<self.n,dtype=np.uint16)
        u[types] = types
        for i in range(self.n):
            h = 1<<i
            t = u.reshape(-1,2*h)
            t[:,h:] |= t[:,:h]
        return u[((1<<self.n)-1)^self.dm]
    def step(self,w,e):
        a = (self.nb[w] | e)[self.cub]
        for _ in range(3):
            a = np.bitwise_and.reduce(a[None,:,:,:] | self.block,axis=1).transpose(1,2,0)
        return w & a[self.uncub]
    def goals(self,req):
        return [(self.ix[c],1<<r,j) for c,r,j in req]

def alive(w,goals,j):
    # W_j is decreasing: failure now also refutes every later membership.
    return all(int(w[i])&b for i,b,h in goals if h>=j)

def simple(B,req):
    goals = B.goals(req)
    e = B.exits(B.types)
    w = B.safe
    for j in range(1,max(t[2] for t in req)+1):
        w = B.step(w,e)
        if not alive(w,goals,j):
            return j
    return 0

def refine(B,req):
    # Each child designates an actual, distinct exterior vertex. The child
    # still allows unlimited unnamed replies, including more of the same type.
    depth = max(t[2] for t in req)
    bg = B.goals(req)
    children = [(int(m),Board(add(B.g,int(m)))) for m in B.types]
    proj = np.array([coords(B.n+1)[1][c] for c in B.cs])
    inside = (1<<B.n)-1
    for rnd in range(1,1000):
        present = np.zeros(1<<B.n,dtype=bool)
        present[[m for m,b in children]] = True
        exits = np.zeros((depth,len(B.cs)),dtype=np.uint16)
        keep = []
        for m,b in children:
            goals = b.goals(req)
            e = b.exits(b.types[present[b.types & inside]])
            w = b.safe
            history = []
            for j in range(depth+1):
                if not alive(w,goals,j):
                    break
                if j == depth:
                    keep.append((m,b))
                    for h,u in enumerate(history):
                        exits[h] |= u*m
                    break
                history.append((w[proj]>>B.n)&1)
                w = b.step(w,e)
        w = B.safe
        for j in range(1,depth+1):
            w = B.step(w,exits[j-1])
            if not alive(w,bg,j):
                return rnd,j,len(keep)
        if len(keep)==len(children):
            return 0,0,len(keep)
        children = keep
    raise AssertionError("finite domain failed to decrease")

cycle = tuple(1<<((i-1)%6) | 1<<((i+1)%6) for i in range(6))
assert [m for m in bits(ext(cycle)) if m&32 and not m&11] == [36,52]
start = time.monotonic()
for t,depth in [(52,5),(36,11)]:
    g = add(cycle,t)
    base = Board(g)
    d1,d2 = (0,2,4),(2,4,5)
    roots = (((1,2,3),5,depth),((0,1,3),6,depth))
    # Branch on two *required* replies rather than two optional names.
    # Both destinations dominate the named graph. The witnesses differ:
    # the first sees 5, the other must miss 5.
    for (c,r,j),d in zip(roots,(d1,d2)):
        assert any(all(base.cl[x]>>y&1 for x,y in zip(c,p)) for p in permutations(d))
        assert not base.safe[base.ix[d]]
    def candidates(B,d,r):
        return [int(m) for m in B.types if m>>r&1 and not m & int(B.dm[B.ix[d]])]
    aopts = candidates(base,d1,5)
    bopts = candidates(base,d2,6)
    assert not set(aopts)&set(bopts)
    req = roots+((d1,7,depth-1),(d2,8,depth-1))
    failed = Counter()
    todo = []
    for a in aopts:
        h = add(g,a)
        for b in bopts:
            for e in range(2):
                m = b+128*e
                if not (ext(h)>>m)&1:
                    continue
                B = Board(add(h,m))
                j = simple(B,req)
                if j:
                    failed[j] += 1
                else:
                    todo.append((a,b,e,B))
    print("first",t,"depth",depth,"mandatory types",aopts,bopts,
          "pair branches refuted by level",dict(sorted(failed.items())),
          "remaining",len(todo),flush=True)
    still = []
    for a,b,e,B in todo:
        rnd,j,num = refine(B,req)
        if not rnd:
            still.append((a,b,e))
        print("  pair",a,b,e,"refinement pass, exclusion level, remaining types",
              rnd,j,num,"elapsed",round(time.monotonic()-start,1),flush=True)
    print("first",t,"unresolved branches",still,flush=True)
```
