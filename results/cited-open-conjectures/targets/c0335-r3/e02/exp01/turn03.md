```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import networkx as nx
import numpy as np

def parts(s,k,h):
    if k == 0:
        if s == 0:
            yield ()
        return
    if not k <= s <= k*h:
        return
    for v in range(min(h,s-k+1),(s+k-1)//k-1,-1):
        for r in parts(s-v,k-1,v):
            yield (v,)+r

def complete(n,D):
    q,r = divmod(n-2,D-1)
    return (D,)*q + ((r+1,) if r else ())

def greedy(t):
    p = [-1]
    for i,d in enumerate(t):
        p.extend([i]*(d-(i!=0)))
    assert len(p)==2+sum(v-1 for v in t) and min(t)>=2
    return p

def mul(p,x):
    s = x[:]
    for i in range(len(p)-1,0,-1):
        s[p[i]] += s[i]
    y = [sum(s[1:])]
    for i in range(1,len(p)):
        y.append(y[p[i]]+s[0]-2*s[i])
    return y

def cw(p,m):
    x = [1]*len(p)
    for _ in range(m):
        x = mul(p,x)
    rr = list(map(F,mul(p,x),x))
    return min(rr),max(rr)

@lru_cache(None)
def ref(n,D):
    l,u = cw(greedy(complete(n,D)),40)
    return l,F((u*10**12).__ceil__(),10**12)

def permutations(t):
    c = Counter(t)
    keys = list(c)
    a = [0]*len(t)
    def visit(i):
        if i==len(a):
            yield tuple(a)
            return
        for v in keys:
            if c[v]:
                c[v] -= 1
                a[i] = v
                yield from visit(i+1)
                c[v] += 1
    return np.array(list(visit(0)),dtype=np.int64)

def cores(k):
    for S in nx.nonisomorphic_trees(k):
        order = list(nx.bfs_tree(S,0))
        ix = {v:i for i,v in enumerate(order)}
        M = np.array([[nx.shortest_path_length(S,u,v) for v in order]
                      for u in order], dtype=np.int64)
        p = [-1]*k
        for u,v in nx.bfs_edges(S,0):
            p[ix[v]] = ix[u]
        yield M,np.array([S.degree(v) for v in order],dtype=np.int64),p

total = Counter()
for k in range(3,11):
    CC = list(cores(k))
    for D in (4,5,6):
        stats = Counter()
        ext = Counter()
        orders = set()
        for n in range(max(D+1,(k-3)*(D-1)+3),(k-1)*(D-1)+3):
            c = complete(n,D)
            assert k-len(c) in (1,2)
            cl,U = ref(n,D)
            threshold = (n*U*U).__ceil__()
            for r in parts(n-2-(D-1),k-1,D-1):
                t = (D,) + tuple(v+1 for v in r)
                p = greedy(t)
                mean = F(sum(mul(p,[1]*n)),n)
                if mean>U:
                    continue
                assert mean<cl and len(p)==n and min(t)>=2
                orders.add(n)
                st = Counter(lists=1)
                P = None
                b = np.array(sorted((D-v for v in t),reverse=True),dtype=np.int64)
                cross = (int(b.sum())**2-int(b@b))//2
                for M,deg,core_parent in CC:
                    if any(v>w for v,w in zip(sorted(deg,reverse=True),t)):
                        continue
                    st["feasible_core_lists"] += 1
                    # Every core edge contribution to W is included in
                    # base'M base/2, with base_i=1+number of local leaves.
                    # Expanding (base-b)'M(base-b)/2 gives a lower bound
                    # valid for every permutation of the deficit list b.
                    base = D+1-deg
                    z0 = M@base
                    wlow = ((n-k)*(n-1) + int(base@z0)//2
                            - int(b@np.sort(z0)[::-1]) + cross)
                    if 2*wlow*U.denominator >= n*U.numerator:
                        st["core_W_pruned"] += 1
                        continue
                    if P is None:
                        P = permutations(t)
                    for off in range(0,len(P),4096):
                        A = P[off:off+4096]-deg
                        A = A[(A>=0).all(axis=1)]
                        if not len(A):
                            continue
                        z = (A+1)@M + n-k
                        ss = (z*z + A*(z+n-2)**2).sum(axis=1)
                        assert int(ss.max())<2**62 and 2*n**5<2**63
                        J = np.flatnonzero(ss<threshold)
                        st["norm_pruned"] += len(A)-len(J)
                        for j in J:
                            a = A[j].tolist()
                            pp = core_parent+[i for i,h in enumerate(a) for _ in range(h)]
                            assert len(pp)==n
                            assert sum(v*v for v in mul(pp,[1]*n))==int(ss[j])
                            for m in (4,8,16,32,64,128):
                                lo,hi = cw(pp,m)
                                if hi<cl:
                                    print("WIN",D,n,"parent array",pp,
                                          "upper(T)",hi,"lower(C)",cl,flush=True)
                                    raise SystemExit
                                if lo>U:
                                    break
                            else:
                                raise ArithmeticError((n,D,t,lo,hi))
                            st["CW_pruned"] += 1
                assert st["feasible_core_lists"]>0
                stats.update(st)
                if n>D*D+1:
                    ext.update(st)
        total.update(stats)
        if stats:
            print("k,D",k,D,"orders",sorted(orders),"all",dict(stats),
                  "outside theorem",dict(ext),flush=True)
print("TOTAL",dict(total))
```
