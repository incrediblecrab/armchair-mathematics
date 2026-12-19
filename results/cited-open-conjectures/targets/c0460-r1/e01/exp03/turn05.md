```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt
import sympy as sp

# Optimize over ALL independent positive thread lengths on the wheel W_h.
# Double subdivision raises radius by at most one: take a BFS tree from
# a center. If the edge is in the tree, its stretched tree has diameter
# at most 2r+2; otherwise attach the two new vertices to the two endpoints
# as leaves. Both constructions give a spanning tree of radius <= r+1.
# Hence reducing a thread from L>=4 to L-2 cannot increase R-r+1:
# R falls by exactly one. It suffices to optimize lengths 1,2,3.
def optimize(h):
    S = 10**30
    def unit(p):
        a = isqrt(S*S//p)
        return a, a + int(a*a*p != S*S)

    # Relative to the unstretched wheel, cost = s*A + t*B + q/2,
    # where s,t count stretched spokes/rim edges, q counts length threes.
    A = 1/sp.sqrt(2*h) + 1/sp.sqrt(6) - 1/sp.sqrt(3*h)
    B = 2/sp.sqrt(6) - sp.Rational(1,3)
    a,b = unit(2*h)
    c,d = unit(6)
    e,f = unit(3*h)
    g,j = unit(9)
    AI, BI = (a+c-f,b+d-e), (2*c-j,2*d-g)
    @lru_cache(None)
    def sign(s,t,z):
        lo = hi = z*(S//2)
        for v,(l,u) in ((s,AI),(t,BI)):
            lo += min(v*l,v*u)
            hi += max(v*l,v*u)
        if lo > 0: return 1
        if hi < 0: return -1
        return int(sp.sign(sp.simplify(s*A+t*B+sp.Rational(z,2))))
    assert sign(1,0,0)>0 and sign(-1,1,0)>=0

    def graph(marks):
        lens = dict(marks)
        adj = [[] for _ in range(h+1)]
        for i in range(h):
            for j,u,v in ((2*i,h,i),(2*i+1,i,(i+1)%h)):
                for _ in range(lens.get(j,1)-1):
                    w = len(adj)
                    adj.append([u])
                    adj[u].append(w)
                    u = w
                adj[u].append(v)
                adj[v].append(u)
        return adj

    def radius(adj):
        r = len(adj)
        for x in range(len(adj)):
            D = [-1]*len(adj)
            D[x] = 0
            todo = deque([x])
            while todo:
                u = todo.popleft()
                for v in adj[u]:
                    if D[v]<0:
                        D[v] = D[u]+1
                        todo.append(v)
            r = min(r,D[u])
        return r

    # Start with a feasible upper bound. In all compressed configurations
    # the hub sees every site within 3, and every rim interior within 4.
    first = ((0,2),)
    r0 = radius(graph(first))
    best = (1,0,-2*(r0-1))
    witness = first
    visited = bfs_calls = 0
    arms = [1]*h
    marks = []
    def cmp(s,t,z):
        return sign(s-best[0],t-best[1],z-best[2])
    def walk(start,s,t,q):
        nonlocal best,witness,visited,bfs_calls
        if cmp(s,t,q-6)>=0:
            return
        visited += 1
        # A sharper upper bound on the eccentricity of the hub. On a
        # stretched rim edge either endpoint gives a route to its interior.
        cap = max((L for j,L in marks if j%2==0),default=1)
        for j,L in marks:
            if j%2:
                i = j//2
                cap = max(cap,(arms[i]+arms[(i+1)%h]+L)//2)
        if cmp(s,t,q-2*(cap-1))<0:
            bfs_calls += 1
            r = radius(graph(marks))
            assert r<=cap<=4
            z = q-2*(r-1)
            if cmp(s,t,z)<0:
                best,witness = (s,t,z),tuple(marks)
        # Any additional marked edge costs at least A.
        if cmp(s+1,t,q-6)>=0:
            return
        # Rotating the wheel puts a marked spoke or rim edge at site 0.
        for j in range(start,2*h if marks else 2):
            for L in (2,3):
                marks.append((j,L))
                if j%2==0: arms[j//2] = L
                walk(j+1,s+int(j%2==0),t+j%2,q+int(L==3))
                if j%2==0: arms[j//2] = 1
                marks.pop()

    walk(0,0,0,0)
    adj = graph(witness)
    r = radius(adj)
    C = Counter(len(N)*len(adj[v]) for u,N in enumerate(adj) for v in N if u<v)
    margin = sum(m/sp.sqrt(p) for p,m in C.items())-r+1
    s,t,z = best
    assert sp.simplify(margin-(h/sp.sqrt(3*h)+sp.Rational(h,3)
                               +s*A+t*B+sp.Rational(z,2)))==0
    print("h =",h,"certified global minimum R-r+1 =",sp.simplify(margin))
    print("radius =",r,"marked (edge,length) =",witness,
          "degree-product counts =",sorted(C.items()))
    print("unpruned states =",visited,"full radius evaluations =",bfs_calls,
          "(edge 2i = spoke i; 2i+1 = rim from i to i+1 mod h)")

for h in (10,13,16,24):
    optimize(h)
```
