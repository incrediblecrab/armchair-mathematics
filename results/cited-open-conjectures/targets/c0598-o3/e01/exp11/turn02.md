```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np
import random, time

start = time.monotonic()
POS = range(11)
side = lambda x: int(x >= 5)
def near(x,y):
    return side(x)==side(y) and (x-y) % (5+side(x)) in (0,1,4+side(x))
def canon(x):
    d = {}
    return tuple(d.setdefault(v,len(d)) for v in x)

@lru_cache(None)
def parts(s):
    return sorted({canon(x) for x in product(range(min(s,4)),repeat=4)})
@lru_cache(None)
def groups(s,h):
    d = {}
    for i,x in enumerate(parts(s)):
        d.setdefault(canon(x[:h]+x[h+1:]),[]).append(i)
    return list(d.values())
@lru_cache(None)
def labeltab(s,h):
    a = np.arange(1<<len(parts(s)),dtype=np.uint32)
    b = np.zeros(len(a),dtype=np.uint16)
    for I in groups(s,h):
        m = sum(1<<i for i in I)
        b[a&m != 0] |= m
    return b
@lru_cache(None)
def terminal(c,l):
    a = np.zeros((len(parts(c)),11,11,11,11),dtype=np.uint16)
    for h in range(3):
        m = sum(1<<i for i,x in enumerate(parts(l)) if x[h]==x[3])
        for k,x in enumerate(parts(c)):
            if x[h] == x[3]:
                for v in POS:
                    ix = [k]+[slice(None)]*4
                    ix[h+1] = ix[4] = v
                    a[tuple(ix)] |= m
    return a
def entry(tab,x,y):
    if x>=5: x,y=y,x
    return tab[6*x+y-5]

def game(tab,c,l):
    # Axes: copy partition; four fixed positions. Bits: label partition.
    T = terminal(c,l)
    full = np.uint16((1<<len(parts(l)))-1)
    cross = [[(y,entry(tab,x,y)) for y in POS if side(x)!=side(y)] for x in POS]
    internal = [[y for y in POS if near(x,y)] for x in POS]
    def copyany(X,h):
        Y = np.empty_like(X)
        for I in groups(c,h):
            v = X[I[0]].copy()
            for i in I[1:]: v |= X[i]
            for i in I: Y[i] = v
        return Y
    def pre(X,h):
        L = labeltab(l,h)[X]             # any label, same copy
        C = copyany(X,h)                 # same label, any copy
        A = labeltab(l,h)[C] if 2 in tab else None
        L,C = (np.moveaxis(z,h+1,0) for z in (L,C))
        if A is not None: A = np.moveaxis(A,h+1,0)
        Y = np.empty_like(X)
        Yh = np.moveaxis(Y,h+1,0)
        for x in POS:
            out = Yh[x]
            out[:] = L[internal[x][0]]
            for y in internal[x][1:]: out |= L[y]
            for y,z in cross[x]:
                if z==2: out |= A[y]
                else:
                    out |= C[y]
                    if z==1: out |= L[y]
        return Y
    W = T
    for turn in range(1,10000):
        B = T | (full ^ pre(full ^ W,3))
        V = pre(pre(pre(B,2),1),0)
        if np.all(V==full): return True,turn
        if np.array_equal(V,W):
            # Check the game's initial quantifiers explicitly.
            for k,cc in enumerate(parts(c)):
                if cc[3] != 0: continue
                copies = [j for j,x in enumerate(parts(c)) if x[:3]==cc[:3]]
                for ll in {x[:3] for x in parts(l)}:
                    m = sum(1<<i for i,x in enumerate(parts(l)) if x[:3]==ll)
                    if np.any(np.all((V[copies]&m)==m,axis=(0,4))):
                        return True,turn
            return False,turn
        assert np.all((V&W)==W)
        W = V
    raise RuntimeError("no fixed point")

def path6(tab,c,l):
    V = list(product(POS,range(c),range(l)))
    n = len(V)
    # Construct adjacency by position blocks, with no loops.
    block = (1<<(c*l))-1
    cm = [((1<<l)-1)<<(i*l) for i in range(c)]
    lm = [sum(1<<(i*l+a) for i in range(c)) for a in range(l)]
    adj = []
    for u,(x,i,a) in enumerate(V):
        m = 0
        for y in POS:
            if side(x)==side(y): b = cm[i] if near(x,y) else 0
            else:
                z = entry(tab,x,y)
                b = block if z==2 else lm[a] | (cm[i] if z==1 else 0)
            m |= b<<(y*c*l)
        adj.append(m ^ (1<<u))
    reached = frontier = 1
    while frontier:
        b = frontier & -frontier
        frontier ^= b
        add = adj[b.bit_length()-1] & ~reached
        frontier |= add
        reached |= add
    allv = (1<<n)-1
    assert reached == allv
    names = {(i,a):sum(1<<v for v,(y,j,b) in enumerate(V) if j<=i+1 and b<=a+1)
             for i in range(c) for a in range(l)}
    @lru_cache(12000)
    def dfs(u,avail,k,i,a):
        opts = adj[u] & avail & names[i,a]
        if k==5:
            return ((opts&-opts).bit_length()-1,) if opts else None
        avail &= ~(adj[u] | (1<<u))
        while opts:
            b = opts & -opts
            opts ^= b
            v = b.bit_length()-1
            _,j,d = V[v]
            w = dfs(v,avail,k+1,max(i,j),max(a,d))
            if w is not None: return (v,)+w
        return None
    for x in POS:
        u = x*c*l
        w = dfs(u,allv,1,0,0)
        if w is not None:
            w = (u,)+w
            assert len(set(w))==6 and all(bool(adj[u]&(1<<v))==(j==i+1)
                      for i,u in enumerate(w) for j,v in enumerate(w) if i<j)
            dfs.cache_clear()
            return tuple(V[u] for u in w)
    dfs.cache_clear()

def grid(test,top):
    # Return the minimum label count for each fixed copy count 1,...,6.
    # A missing threshold is 99. Rows are monotone because of retraction.
    memo = {}
    def q(c,l):
        key = min(top,c),min(top,l)
        if key not in memo: memo[key]=test(*key)
        return memo[key]
    def boundary(c,low,hi):
        if not q(c,min(hi,top)): return 99
        while low<hi:
            m=(low+hi)//2
            if q(c,m): hi=m
            else: low=m+1
        return low
    if not q(top,top): return (99,)*6
    row = []
    for c in range(1,top+1):
        row.append(boundary(c,1,min(row[-1] if row else top,top)))
    return tuple(row+[row[-1]]*(6-top))

tables = []
def add(name,f):
    tab=tuple(f(i,j) for i in range(5) for j in range(6))
    if tab not in [t for _,t in tables]: tables.append((name,tab))
for z in (0,1,2): add("constant"+str(z),lambda i,j:z)
for a,b in ((1,0),(2,0),(2,1),(1,2),(0,1),(0,2)):
    for name,pred in [
        ("singleton",lambda i,j:i==j==0),("matching",lambda i,j:i==j),
        ("diagonal-band",lambda i,j:(j-i)%6 in (0,1)),
        ("checker",lambda i,j:(i+j)%2==0),
        ("corner",lambda i,j:i in (0,1) and j in (0,1)),
        ("cross",lambda i,j:i==0 or j==0)]:
        add(f"{name}:{a}/{b}",lambda i,j:a if pred(i,j) else b)
rng=random.Random(310721)
for n in range(90):
    weights=[(6,3,1),(3,6,1),(6,1,3),(1,3,6),(1,1,1)][n%5]
    add(f"random{n}",lambda i,j:rng.choices(range(3),weights)[0])

hist=Counter()
near_miss = Counter()
for n,(name,tab) in enumerate(tables):
    if time.monotonic()-start>235: break
    g=grid(lambda c,l:not game(tab,c,l)[0],5)
    p=grid(lambda c,l:path6(tab,c,l) is not None,6)
    key=(g,p)
    hist[key]+=1
    if hist[key]==1:
        print("profile",name,''.join(map(str,tab)),"g",g,"p",p,flush=True)
    for c,(a,b) in enumerate(zip(g,p),1):
        if a<b:
            print("CANDIDATE",tab,c,a,game(tab,c,a),path6(tab,c,a),flush=True)
            raise SystemExit
        if a==b!=99 and not near_miss:
            print("finite tie",name,c,a,"induced P6",path6(tab,c,a),flush=True)
            near_miss[name]+=1
    if n%10==0: print("completed",n+1,"seconds",round(time.monotonic()-start,2),flush=True)
print("histogram",sorted(hist.items()),"total",sum(hist.values()),flush=True)
```
