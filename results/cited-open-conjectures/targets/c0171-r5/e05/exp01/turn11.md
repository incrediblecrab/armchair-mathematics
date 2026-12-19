```python
from math import isqrt
from fractions import Fraction
from collections import Counter

# Independent integer check. For A,H >= 0 and integer K,
# sqrt(A)+sqrt(H) < sqrt(K) iff K >= A+H+1+floor(2*sqrt(AH)).
counts = Counter()
worst = None
for L in range(2, 45):
    for N in range(max(3, L), 8*L):
        B = 5*N - 2*L
        A = (N-L)**2 * B
        for D in range(3, N+1):
            H = D*L**3
            threshold = A + H + 1 + isqrt(4*A*H)
            for s in (0, 1):
                for u in (1, 2, 3):
                    q = min(2*L, N-D+2+s+u)
                    if 4*q*D*B < threshold:
                        continue
                    counts[u,s] += 1
                    # R >= [12*D*N/(7*(D+3)) + 2*u/3]/sqrt(D) + s/2.
                    # Violation would require x^2/(D*y^2) < 1.
                    x = 72*D*N + 28*u*(D+3)
                    y = 21*(D+3)*(q-s)
                    score = Fraction(x*x, D*y*y)
                    item = (score, (L,N,D,u,s,q))
                    if worst is None or item < worst:
                        worst = item
print("packed counts by (truncated support count, long arm):",sorted(counts.items()))
print("total:",sum(counts.values()),"minimum squared ratio and minimizing tuple:",worst)
assert sum(counts.values()) == 19718 and worst[0] >= 1

# Audit the pendant-normalization step on every eligible atlas graph.
# A certificate removes one or two off-core vertices, retains the whole
# cyclic core, and has R(G)-R(H) >= rad(G)-rad(H), with an exact sign.
import networkx as nx
from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def radical(j):
    a=max(i for i in range(1,isqrt(j)+1) if j%(i*i)==0)
    s=j//(a*a)
    return s,Fraction(1,a*s)

def gap(g):
    z=Counter({1:-nx.radius(g)})
    for v,w in g.edges():
        s,c=radical(g.degree(v)*g.degree(w))
        z[s]+=c
    return z

def nonnegative(x,y):
    z={s:x.get(s,0)-y.get(s,0) for s in x.keys() | y.keys()}
    if not any(z.values()): return True
    for bits in (32,64,128):
        lo=hi=0
        for s,c in z.items():
            a=isqrt(s<<(2*bits))
            b=a+(a*a != s<<(2*bits))
            lo+=c*(a if c>=0 else b)
            hi+=c*(b if c>=0 else a)
        if lo>0: return True
        if hi<0: return False
    raise ArithmeticError(z)

audit=Counter()
for g in nx.graph_atlas_g():
    if len(g)<3 or not nx.is_connected(g) or g.number_of_edges()<len(g): continue
    core=nx.k_core(g,2)
    if list(nx.bridges(core)): continue
    off=set(g)-set(core)
    normal=(all(g.degree(v)-core.degree(v)<=1 for v in core)
            and all(g.degree(v)<=2 for v in off)
            and sum(g.degree(v)==2 for v in off)<=1)
    if normal:
        audit["already reduced"]+=1
        continue
    original=gap(g)
    found=False
    for k in (1,2):
        for deleted in combinations(sorted(off),k):
            h=g.copy()
            h.remove_nodes_from(deleted)
            if nx.is_connected(h) and nonnegative(original,gap(h)):
                audit["certified removal of "+str(k)]+=1
                found=True
                break
        if found: break
    assert found, sorted(g.edges())
print("single-core pendant audit through order seven:",dict(audit))
```
