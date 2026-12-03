```python
from itertools import combinations_with_replacement, product
from collections import defaultdict, deque
from functools import lru_cache
from math import comb, prod
from time import monotonic
import base64, zlib
import numpy as np

def K(m):
    r = m - m % 2
    return (1 << (m-r)) * sum(comb(r,j) for j in range((r+12)//2,r+1))

P = max(K(m)*K(62-m) for m in range(12,51))
bits = (1,2,4)
print("P", P, flush=True)

def types():
    for k in range(7):
        for mixed in combinations_with_replacement(range(1,7), k):
            u = tuple(mixed.count(j) for j in range(1,7))
            s = [sum(bool(j & b) for j in mixed) for b in bits]
            h = 30-s[0]
            if [h+x for x in s] != [30,30,32]:
                continue
            if u <= tuple(u[j-1] for j in (2,1,3,4,6,5)):
                yield (62-k-h, *u, h)

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def graph(d):
    g,h = d[0],d[7]
    s = d[1:7]
    cuts = {}
    for t in product(*(range(v+1) for v in s)):
        X = tuple(a-sum(t[j-1] for j in range(1,7) if j & b)
                  for a,b in zip((21,21,22),bits))
        V = tuple(a-sum(s[j-1]-t[j-1] for j in range(1,7) if not j & b)
                  for a,b in zip((22,22,21),bits))
        cuts[t] = X,V
    assert 2*min(min(X) for X,V in cuts.values()) >= h
    assert 2*min(min(V) for X,V in cuts.values()) >= g
    def mixed(t,u):
        return (sum(max(0,a+b-c) for a,b,c in zip(t,u,s)),
                sum(max(0,c-a-b) for a,b,c in zip(t,u,s)))
    M = {(t,u):mixed(t,u) for t in cuts for u in cuts}
    cells = defaultdict(list)
    for t,(X,V) in cuts.items():
        cx = max(h+12-M[t,u][0]-min(A) for u,(A,B) in cuts.items())
        cv = max(g+12-M[t,u][1]-min(B) for u,(A,B) in cuts.items())
        for x in range(min(X),h+1):
            for v in range(min(V),g+1):
                tag = sum(b for b,a,e in zip(bits,X,V) if x>=a and v>=e)
                if tag:
                    cells[t,min(x,cx),min(v,cv),tag].append((g-v,*t,x))
    keys = list(cells)
    ranges = []
    for key in keys:
        rows = cells[key]
        xx = [a[-1] for a in rows]
        vv = [g-a[0] for a in rows]
        ranges.append((min(xx),max(xx),min(vv),max(vv)))
    adj = [0]*len(keys)
    for i,(t,_,_,tag) in enumerate(keys):
        x,X,v,V = ranges[i]
        for j in range(i+1):
            u = keys[j][0]
            y,Y,w,W = ranges[j]
            a,b = M[t,u]
            lo_bad = x+y-h+a < 12 or v+w-g+b < 12
            hi_bad = X+Y-h+a < 12 or V+W-g+b < 12
            assert lo_bad == hi_bad
            if lo_bad:
                assert not tag & keys[j][-1] and i != j
                adj[i] |= 1<<j
                adj[j] |= 1<<i
    twins = defaultdict(list)
    for i,key in enumerate(keys):
        twins[key[-1],adj[i]].append(i)
    groups = list(twins.values())
    owner = {i:j for j,group in enumerate(groups) for i in group}
    rows = [[a for i in group for a in cells[keys[i]]] for group in groups]
    tag = [keys[group[0]][-1] for group in groups]
    N = [sum(1<<j for j in {owner[i] for i in indices(adj[group[0]])})
         for group in groups]
    wt = [sum(prod(comb(e,v) for e,v in zip(d,a)) for a in group) for group in rows]
    assert all(sum(w for m,w in zip(tag,wt) if m & b)==P for b in bits)
    return rows,tag,N,wt

def search(d,seconds=13):
    rows,tag,N,wt = graph(d)
    n = len(N)
    full = (1<<n)-1
    Cbit = min(bits,key=lambda b:tag.count(b))
    A,B = (b for b in bits if b!=Cbit)
    private = sum(1<<i for i in range(n) if tag[i]==Cbit)
    left = sum(1<<i for i in range(n) if tag[i]&A)
    right = full ^ (private|left)
    assert all(tag[i]&B for i in indices(right))
    @lru_cache(maxsize=16384)
    def weight(mask):
        return sum(wt[i] for i in indices(mask))
    @lru_cache(maxsize=4096)
    def cut(L,R):
        # Complement of a minimum weighted vertex cover of this bipartite graph.
        src,sink = n,n+1
        inf = weight(L|R)+1
        E = [[] for _ in range(n+2)]
        to,cap = [],[]
        def edge(i,j,w):
            k = len(to)
            E[i].append(k)
            E[j].append(k+1)
            to.extend((j,i))
            cap.extend((w,0))
        for i in indices(L):
            edge(src,i,wt[i])
            for j in indices(N[i]&R):
                edge(i,j,inf)
        for j in indices(R):
            edge(j,sink,wt[j])
        flow = 0
        while True:
            level = [-1]*(n+2)
            level[src] = 0
            q = deque([src])
            while q:
                i = q.popleft()
                for e in E[i]:
                    j = to[e]
                    if cap[e] and level[j]<0:
                        level[j] = level[i]+1
                        q.append(j)
            if level[sink]<0:
                break
            pos = [0]*(n+2)
            def push(i,lim):
                if i==sink:
                    return lim
                while pos[i]<len(E[i]):
                    e = E[i][pos[i]]
                    j = to[e]
                    if cap[e] and level[j]==level[i]+1:
                        f = push(j,min(lim,cap[e]))
                        if f:
                            cap[e] -= f
                            cap[e^1] += f
                            return f
                    pos[i] += 1
                return 0
            while (f:=push(src,inf)):
                flow += f
        S = sum(1<<i for i in indices(L) if level[i]>=0)
        S |= sum(1<<j for j in indices(R) if level[j]<0)
        assert weight(S)==inf-1-flow
        return S

    deadline = monotonic()+seconds
    best,solution = P,left
    nodes = leaves = 0
    def dfs(active,picked,value):
        nonlocal best,solution,nodes,leaves
        nodes += 1
        if nodes%32==0 and monotonic()>deadline:
            raise TimeoutError
        if value+weight(active)<=best:
            return
        L,R,C = active&left,active&right,active&private
        for i in indices(C):
            if not N[i]&L:
                L |= 1<<i
                C ^= 1<<i
            elif not N[i]&R:
                R |= 1<<i
                C ^= 1<<i
        H = cut(L,R)
        if not C:
            leaves += 1
        upper = value+weight(H)+weight(C)
        if upper<=best:
            return
        F = H | sum(1<<i for i in indices(C) if not N[i]&H)
        if value+weight(F)>best:
            best,solution = value+weight(F),picked|F
        if upper<=best:
            return
        # In a maximum solution, taking i forces in every private vertex
        # whose remaining neighborhood is contained in i's. Excluding i
        # therefore rules out every private vertex with a larger neighborhood.
        neigh = {i:N[i]&active for i in indices(C)}
        def branch_score(i):
            down = sum(not (v & ~neigh[i]) for v in neigh.values())
            up = sum(not (neigh[i] & ~v) for v in neigh.values())
            return (min(up,down),up+down,wt[i])
        i = max((i for i in neigh if N[i]&H),key=branch_score)
        take = sum(1<<j for j,v in neigh.items() if not (v & ~neigh[i]))
        drop = sum(1<<j for j,v in neigh.items() if not (neigh[i] & ~v))
        dfs(active & ~(take|neigh[i]),picked|take,value+weight(take))
        dfs(active & ~drop,picked,value)
    try:
        dfs(full,0,0)
        status = "EXACT"
    except TimeoutError:
        status = "OPEN"
    assert weight(solution)==best and all(not N[i]&solution for i in indices(solution))
    print(d,status,best,"gain",best-P,"vertices",n,"private",private.bit_count(),
          "nodes",nodes,"bipartite leaves",leaves,flush=True)
    if best>P:
        chosen = sorted(a for i in indices(solution) for a in rows[i])
        arr = np.array(chosen,dtype=np.int16)
        dim = np.array(d,dtype=np.int16)
        mi = mz = 62
        for k in range(0,len(arr),32):
            z = arr[k:k+32,None,:]+arr[None,:,:]-dim
            mi = min(mi,int(np.maximum(z,0).sum(axis=2).min()))
            mz = min(mz,int(np.maximum(-z,0).sum(axis=2).min()))
        exact = sum(prod(comb(e,v) for e,v in zip(d,a)) for a in chosen)
        assert mi>=12 and mz>=12 and exact==best
        print("CERTIFICATE d, weight, min intersection, max union, vector count:",
              d,exact,mi,62-mz,len(chosen))
        print("Rows in atom order 0..7, eight uint8 per row, zlib then base85:",
              base64.b85encode(zlib.compress(arr.astype('uint8').tobytes())).decode(),flush=True)
        return True
    return False

for d in types():
    if search(d):
        break
```
