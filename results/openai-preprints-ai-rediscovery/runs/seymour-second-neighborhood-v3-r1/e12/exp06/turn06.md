```python
from itertools import combinations
from functools import reduce
from operator import or_
from collections import Counter
import numpy as np
import networkx as nx
import sympy as sp

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

best = None
stats = Counter()

def test(F, k):
    global best
    n = len(F)
    C = [0]*(1 << n)
    for s in range(1,1 << n):
        b = s & -s
        C[s] = C[s^b] | b | F[b.bit_length()-1]
    M = np.array([[2*((F[v] >> j)&1)-((C[F[v]] >> j)&1) for j in range(n)]
                  for v in range(n)], dtype=np.int64)
    D = abs(round(np.linalg.det(M)))
    if not D:
        return
    N = np.rint(np.linalg.inv(M)*D).astype(np.int64)
    assert np.array_equal(M @ N, D*np.eye(n,dtype=np.int64))
    w = list(map(int,N[:,k]))
    if min(w)<0:
        return
    W = [sum(w[j] for j in bits(s)) for s in range(1 << n)]
    if any(2*W[s]>W[C[s]] for f in F for s in subs(f) if s!=f):
        return
    for l in range(n):
        y = list(map(int,N[l,:]))
        if min(y)<0 or not w[l]:
            continue
        for d in bits(F[k]):
            if d==l or 2*w[d]<D:
                continue
            stats[n] += 1
            A = [f & sum(1<<u for u in range(n) if 2*w[u] > D*(v==k and u==d))
                 for v,f in enumerate(F)]
            for S in range(1,1 << n):
                if not S>>l&1 or S>>d&1:
                    continue
                cap = sep = 0
                for v in range(n):
                    if not y[v]:
                        continue
                    U = S & A[v]
                    a = 2*W[U]
                    cap += y[v]*min(a,W[C[U]&~S])
                    sep += y[v]*min(a,sum(W[F[u]&~S] for u in bits(U)))
                req = D*w[l]
                assert cap>=req
                score = (int(cap==req and sep>cap),int(sep>cap),
                         -sp.Rational(cap,req) if sep>cap else -100,
                         -n, -sum(y)-sum(w))
                if best is None or score>best[0]:
                    best = (score, F[:], k,d,l, S, D,w,y, cap,sep,req)
                    if score[0]:
                        return

test([48,8,11,16,6,20],5)
for q in (2,3,4):
    m = 2*q+1
    core = [sum(1<<((i+h)%m) for h in range(1,q+1)) for i in range(m)]
    for O in combinations(range(m), q+1):
        if 0 not in O:
            continue
        o = sum(1<<i for i in O)
        for h in subs(((1<<m)-1)^o):
            if h:
                test([f|(((h>>i)&1)<<m) for i,f in enumerate(core)]+[o],m)
            if best and best[0][0]:
                break
        if best and best[0][0]:
            break
    if best and (best[0][0] or (q>=3 and best[0][1])):
        break

score,F,k,d,l,S,D,w,y,cap,sep,req = best
print("admissible marked triples examined by order",dict(stats))
print("score, F, k,d,l, S, D,w,y, union, separate, required:",best)
n=len(F)
P=[[0]*n for _ in F]
for v,f in enumerate(F):
    a=[2*w[i]*int(bool(f>>i&1))-D*(v==k and i==d) for i in range(n)]
    R=reduce(or_,(F[i] for i in bits(f)),f)
    b=[w[j]*int(bool(R>>j&1)) for j in range(n)]
    assert min(a)>=0 and sum(a)==sum(b)
    G=nx.DiGraph()
    G.add_nodes_from(["s","t"])
    for i in range(n):
        G.add_edge("s",("a",i),capacity=a[i])
        G.add_edge(("b",i),"t",capacity=b[i])
        for j in bits(F[i]|(1<<i)):
            G.add_edge(("a",i),("b",j),capacity=sum(a)+1)
    val,t=nx.maximum_flow(G,"s","t")
    assert val==sum(a)
    edges=[(i,j,mass) for i in range(n) for (_,j),mass in t["a",i].items() if mass>0]
    for i,j,mass in edges:
        P[i][j]+=y[v]*mass
    print("row",v,edges)
div=[sum(P[i])-sum(row[i] for row in P) for i in range(n)]
assert div==[req*((i==l)-(i==d)) for i in range(n)]
print("positive pooled nonloops",[(i,j,P[i][j]) for i in range(n)
                                  for j in range(n) if i!=j and P[i][j]])
print("divergence",div,"cut",list(bits(S)))
```
