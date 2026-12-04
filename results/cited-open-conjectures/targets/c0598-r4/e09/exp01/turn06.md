```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def comps(A,m):
    while m:
        c = f = m & -m
        while f:
            a = 0
            for i in bits(f):
                a |= A[i]
            f = a & m & ~c
            c |= f
        yield c
        m ^= c

def paths(A,k,first=False):
    def dfs(i,r,d):
        opts = A[i]&r
        if d==1:
            return opts.bit_count()
        t = 0
        for j in bits(opts):
            t += dfs(j,r&~A[i],d-1)
            if first and t:
                break
        return t
    t = 0
    for i in range(len(A)):
        t += dfs(i,((1<<len(A))-1)^(1<<i),k-1)
        if first and t:
            return 1
    assert t%2==0
    return t//2

def game(G,h,k):
    n = len(G)
    H = (1<<h)-1
    C = [s|(1<<i) for i,s in enumerate(G)]
    N = np.array([s&H for s in C],dtype=np.uint32)
    W = np.full((n,)*k,H,dtype=np.uint32)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        W &= ~N.reshape(dims)
    tab = []
    for base in range(0,h,8):
        t = [0]*256
        for m in range(1,256):
            j = base+(m&-m).bit_length()-1
            t[m] = t[m&(m-1)] | (C[j]&H if j<h else 0)
        tab.append(np.array(t,dtype=np.uint32))
    ns = [list(bits(s)) for s in C]
    width = max(map(len,ns))
    moves = np.array([p+[p[0]]*(width-len(p)) for p in ns])
    indx = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    hist = []
    while True:
        t = W[indx]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        V = np.zeros_like(W)
        for j,t in enumerate(tab):
            V |= t[(W>>(8*j))&255]
        for j in range(k):
            V = np.bitwise_and.reduce(np.take(V,moves,axis=j),axis=j+1)
        V &= W
        if np.array_equal(V,W):
            return W,hist
        W = V

# H0 is the disjointness graph on the edges of K_{2,2,2}.
# The three new blocks have respective gateway incidences x only,
# y only, and neither. Each sees 0, M, U0, or M+U0 of H0.
F = [e for e in combinations(range(6),2) if e[0]//2!=e[1]//2]
H0 = [sum(1<<j for j,f in enumerate(F) if set(e).isdisjoint(f)) for e in F]
M = sum(1<<i for i,e in enumerate(F) if 0 in e)
old = (1<<12)-1
masks = (0,M,old^M,old)

def build(neigh,cross,inside,size):
    H = H0[:]
    blocks = []
    for i in range(3):
        q = masks[neigh[i]]
        for j in range(i):
            if cross>>(i*(i-1)//2+j)&1:
                q |= blocks[j]
        b = 0
        for _ in range(size):
            w = 1<<len(H)
            H = add(H,q | (b if inside>>i&1 else 0))
            b |= w
        blocks.append(b)
    x,y = M|blocks[0],M|blocks[1]
    return H,x,y,add(add(add(H,x),y),3<<len(H))

counts = Counter()
reps = {}
for neigh in product(range(4),repeat=3):
    for cross in range(8):
        # Swap the names x,y to eliminate isomorphic rooted quotients.
        swapped = ((cross&1)|((cross&2)<<1)|((cross&4)>>1))
        if (neigh[1],neigh[0],neigh[2],swapped)<(*neigh,cross):
            continue
        H,x,y,G = build(neigh,cross,0,1)
        h = len(H)
        full = (1<<h)-1
        if len(list(comps(H,full)))!=1:
            continue
        counts["connected_quotients"] += 1
        if any(0 < (H[p]&c) < c for c in comps(H,full&~(x|y))
               for p in bits(x^y)):
            continue
        counts["uniform_quotients"] += 1
        if paths(G,6,True):
            continue
        counts["P6_free_quotients"] += 1
        for inside in range(8):
            # A P6 cannot use two vertices of a proper twin block:
            # no two vertices of P6 are twins. Check again on representatives.
            H,x,y,G = build(neigh,cross,inside,3)
            h = len(H)
            full = (1<<h)-1
            W,hist = game(G,h,2)
            counts["expanded_checked"] += 1
            if not W.any():
                continue
            assert W.all()
            counts["guarded_seed"] += 1
            dx = sum(c for c in comps(H,full^x) if c&y)
            dy = sum(c for c in comps(H,full^y) if c&x)
            rx,ry = int(W[h,h])&dx,int(W[h+1,h+1])&dy
            touched = bool(rx or ry)
            counts["touched_D"] += touched
            if not touched:
                continue
            dmax = max(s.bit_count() for s in G)
            degree_ok = len(G)>=dmax+13
            counts["touched_meets_degree_bound"] += degree_ok
            C = [s|(1<<i) for i,s in enumerate(G)]
            dom = next((t for t in combinations(range(len(G)),3)
                        if C[t[0]]|C[t[1]]|C[t[2]]==(1<<len(G))-1),None)
            key = (degree_ok,dom is None)
            if dom is None:
                V,hh = game(G,len(G),3)
                counts["touched_no_dom3"] += 1
                if V.all():
                    print("COUNTEREXAMPLE PARAMETERS",neigh,cross,inside,
                          paths(G,6),hh,flush=True)
            elif key not in reps:
                V,hh = game(G,len(G),3)
            if key not in reps:
                reps[key] = (neigh,cross,inside,dx,dy,rx,ry,hist,dom,hh,
                             len(G),dmax,paths(G,5),paths(G,6))
                print("touched representative",key,reps[key],flush=True)
print("totals",dict(counts))
```
