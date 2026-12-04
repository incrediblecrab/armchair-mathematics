```python
from math import gcd, isqrt
from collections import Counter
from functools import lru_cache
from sympy import primerange, primitive_root

def det(v, w):
    return v[0]*w[1] - v[1]*w[0]

def misses_all_frames(p, D, k):
    P = [((i+1)//2, i//2) for i in range(k)]
    Qinv = {(X-x)*pow(Y-y, -1, p) % p
            for i,(x,y) in enumerate(P) for X,Y in P[i+2:]}
    for E in D[:4]:
        for F in D[:4]:
            if E == F:
                continue
            slopes = {det(E,V)*pow(det(V,F), -1, p) % p
                      for V in D if V != E and V != F}
            if len({d*b % p for d in slopes for b in Qinv}) < p-1:
                return False
    return True

def search(p, D, edge_count, k, budget):
    n = p*p
    layers = []
    for dx,dy in D:
        if dx == 0:
            layers.append([((1 << p)-1) << (x*p) for x in range(p)])
        else:
            layers.append([sum(1 << (x*p+(dy*x+b) % p) for x in range(p))
                           for b in range(p)])

    @lru_cache(maxsize=2048)
    def near(v):
        x,y = divmod(v,p)
        closed = edge = 0
        for i,((dx,dy),L) in enumerate(zip(D,layers)):
            b = (y-dy*x) % p if dx else x
            closed |= L[b]
            if i < edge_count:
                edge |= L[b]
        return closed, edge

    nodes = 0
    P = [0]
    def dfs(v, free):
        nonlocal nodes
        nodes += 1
        if nodes > budget:
            raise TimeoutError
        closed,edge = near(v)
        choices = edge & free
        next_free = free & ~closed
        while choices:
            bit = choices & -choices
            choices ^= bit
            w = bit.bit_length()-1
            P.append(w)
            if len(P) == k or dfs(w, next_free):
                return True
            P.pop()
        return False

    free = ((1 << n)-1) ^ near(0)[0]
    try:
        for dx,dy in D[:edge_count]:
            v = dx*p+dy
            P.append(v)
            if dfs(v,free):
                return "found", tuple(divmod(w,p) for w in P), nodes
            P.pop()
        return "exhausted", None, nodes
    except TimeoutError:
        return "budget", None, nodes
    finally:
        near.cache_clear()

def verify(p,D,P):
    assert len(set(P)) == len(P)
    required = 4
    for i,(x,y) in enumerate(P):
        for j in range(i+1,len(P)):
            X,Y = P[j]
            d = (0,1) if X == x else (1,(Y-y)*pow(X-x,-1,p) % p)
            assert (d in D) == (j == i+1)
            if j == i+1:
                required = max(required, 1+D.index(d))
    return required

status = Counter()
coverage = Counter()
unresolved = []
sample = None
hardest = (0,None)
for p in map(int,primerange(11,128)):
    h = int(primitive_root(p))
    S = 1 + 2*isqrt(p)
    for e in range(1,p-1):
        if gcd(e,p-1) != 1:
            continue
        g = pow(h,e,p)
        D = [(1,0),(0,1)] + [(1,pow(g,j,p)) for j in range(S-2)]
        if not misses_all_frames(p,D,S+2):
            continue
        status["exceptional_roots"] += 1
        top = S
        while top >= 4:
            k = top+2
            result,P,nodes = search(p,D[:top],4,k,10000)
            status["four_direction_DFS_"+result] += 1
            if result != "found":
                result,P,nodes = search(p,D[:top],top,k,150000)
                status["full_direction_DFS_"+result] += 1
            if result != "found":
                unresolved.append((p,g,top,k,result,nodes))
                top -= 1
                continue
            bottom = verify(p,D[:top],P)
            assert len(P) == k
            for s in range(bottom,top+1):
                coverage["direction_sets"] += 1
                coverage["(s,k)_pairs"] += s-2  # 5 <= k <= s+2
            if nodes > hardest[0]:
                hardest = (nodes,(p,g,top,bottom,k))
            if sample is None or k > sample[3]:
                sample = (p,g,top,k,bottom,P)
            top = bottom-1

assert status["exceptional_roots"] == 82
print("DFS results:", dict(status))
print("Coverage within the 82 roots:", dict(coverage))
print("Unresolved (exhausted is distinct from budget):", unresolved)
print("Most nodes for a successful DFS (nodes; p,g,s,min_s,k):", hardest)
print("Largest exceptional target certificate (p,g,s,k,min_s,ordered vertices):", sample)
```
