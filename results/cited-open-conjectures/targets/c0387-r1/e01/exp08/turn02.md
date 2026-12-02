```python
from itertools import accumulate
from math import comb
from functools import lru_cache
import numpy as np
import networkx as nx

def graph(kind, n):
    G = nx.Graph()
    if kind == "four":
        for j in range(2*n):
            for r in range(4):
                if r < 3:
                    G.add_edge((j,r),(j,r+1))
                if r in (0,3) or (r == 1) == (j % 2 == 0):
                    G.add_edge((j,r),((j+1)%(2*n),r))
    else:
        for i in range(1,n+1):
            for j in range(6):
                G.add_edge((i,j),(i,(j+1)%6))
                if i < n and j%2 == i%2:
                    G.add_edge((i,j),(i+1,j))
                if i == 1 and j%2 == 0:
                    G.add_edge((0,0),(i,j))
                if i == n and j%2 == n%2:
                    G.add_edge((n+1,0),(i,j))
    assert nx.is_connected(G) and nx.is_bipartite(G) and nx.check_planarity(G)[0]
    assert all(d == 3 for _,d in G.degree())
    return G

def direct_count(G,k):
    colors = nx.bipartite.color(G)
    black = sorted(v for v in G if colors[v])
    white = {v:i for i,v in enumerate(sorted(set(G)-set(black)))}
    nbr = [tuple(white[v] for v in G[u]) for u in black]
    @lru_cache(None)
    def visit(i,remaining):
        if i == len(nbr):
            return int(not any(remaining))
        a,b,c = nbr[i]
        total = 0
        for x in range(min(k,remaining[a])+1):
            for y in range(max(0,k-x-remaining[c]),min(k-x,remaining[b])+1):
                s = list(remaining)
                s[a] -= x
                s[b] -= y
                s[c] -= k-x-y
                total += visit(i+1,tuple(s))
        return total
    result = visit(0,(k,)*len(white))
    visit.cache_clear()
    return result

for kind,expected in [('hex',[1,27,300,1974,9201]),('four',[1,41,606,4986,27951])]:
    G = graph(kind,2)
    L = [direct_count(G,k) for k in range(5)]
    assert L == expected
    print("direct vertex counts",kind,2,L,flush=True)

def four_traces(k,N):
    ans = [0]*(N+1)
    for p in range(-2*k,k+1):
        # A state (a,b,c) in this block is determined by (a,c), b=a-c-p.
        states = [(a,c) for a in range(k+1)
                  for c in range(max(0,a-p-k),min(k,a-p)+1)]
        m = len(states)
        by_a = [[] for _ in range(k+1)]
        by_c = [[] for _ in range(k+1)]
        for i,(a,c) in enumerate(states):
            by_a[a].append((i,c))
            by_c[c].append((i,k-a+1))
        def step(v):
            out = [0]*m
            cols = [0]*(k+1)
            for c in range(k,-1,-1):
                for i,j in by_a[k-c]:
                    cols[j] += v[i]
                if not by_c[c]:
                    continue
                sums = list(accumulate(cols,initial=0))
                lo = max(0,-c-p)
                if lo <= k:
                    base = sums[lo]
                    for i,hi in by_c[c]:
                        if hi > lo:
                            out[i] = sums[hi]-base
            return out
        degree = max(step([1]*m))
        if degree == 0:
            continue
        # Pack the columns of each power into nonoverlapping integer lanes.
        # T is binary, so every entry of T^n is at most degree^(n-1).
        limbs = (pow(degree,N-1).bit_length()+15)//16
        bits = 16*limbs
        rowbytes = 2*limbs*m
        z = [1<<(bits*i) for i in range(m)]
        assert m*m*65535**2 < (1<<63)
        for n in range(1,N+1):
            z = step(z)
            if n < 2 or k > 2*n:
                continue
            # Frobenius norm squared, with a small exact Gram matrix on limbs.
            buf = b"".join(row.to_bytes(rowbytes,"little") for row in z)
            arr = np.frombuffer(buf,dtype="<u2").reshape(m*m,limbs)
            used = (pow(degree,n-1).bit_length()+15)//16
            X = np.ascontiguousarray(arr[:,:used],dtype=np.int64)
            gram = X.T @ X
            ans[n] += sum(int(gram[i,j])<<(16*(i+j))
                          for i in range(used) for j in range(used))
    return ans

N = 14
data = {n:[] for n in range(2,N+1)}
for k in range(2*N+1):
    ans = four_traces(k,N)
    for n in data:
        if k <= 2*n:
            data[n].append(ans[n])
    if k%7 == 0:
        print("done through four-row margin",k,flush=True)
higher = 0
nonpositive = []
for n,L in data.items():
    d,s,q = 4*n+1,4*n-1,2*n-1
    h = [sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
         for i in range(q+2)]
    g = []
    for i in range(q+1):
        g.append(h[i]-sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)))
    assert h[q+1] == sum(x*comb(s-2*j,q+1-j) for j,x in enumerate(g))
    if n == 7:
        assert (g[2],g[-1]) == (348162951,2197663292756529056)
    higher += len(g)-2
    nonpositive += [(n,i,x) for i,x in enumerate(g) if x<=0]
    if n in (2,3,8,11,N) or min(g)<0:
        print("four",n,"gamma_1, gamma_2, gamma_top",g[1],g[2],g[-1],flush=True)
print("four higher coefficients checked",higher,"nonpositive",nonpositive)
```
