```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import networkx as nx

@lru_cache(None)
def term(j):
    a = max(i for i in range(1,isqrt(j)+1) if j%(i*i)==0)
    s = j//(a*a)
    return s,Q(1,a*s)

def add(z,j,c=1):
    s,h = term(j)
    z[s] += c*h

def sign(z):
    if not any(z.values()): return 0
    for bits in (32,64,128,256):
        L=U=0
        for s,c in z.items():
            a=isqrt(s<<(2*bits))
            b=a+(a*a != (s<<(2*bits)))
            L += c*(a if c>=0 else b)
            U += c*(b if c>=0 else a)
        if L>0: return 1
        if U<0: return -1
    raise ArithmeticError(z)

def index(g):
    z=Counter()
    for u,v in g.edges():
        add(z,g.degree(u)*g.degree(v))
    return z

def increment(g,u,v):
    z=Counter()
    add(z,g.degree(u)*g.degree(v),-1)
    for x,y in ((u,v),(v,u)):
        d=g.degree(x)
        for w in g[x]:
            if w!=y:
                add(z,(d-1)*g.degree(w))
                add(z,d*g.degree(w),-1)
    return z

cores=[g for g in nx.graph_atlas_g() if 3<=len(g)<=5
       and nx.is_connected(g) and not list(nx.bridges(g))]
stats=Counter()
both=None
for core in cores:
    N=len(core)
    for mask in range(1<<N):
        supports=[v for v in core if mask>>v&1]
        for arm in [None]+supports:
            g=core.copy()
            for v in supports:
                g.add_edge(v,N+v)
                if v==arm: g.add_edge(N+v,2*N+v)
            original=index(g)
            total=Counter()
            allpos=True
            for u,v in core.edges():
                inc=increment(g,u,v)
                allpos &= sign(inc)>0
                total.update(inc)
                g.remove_edge(u,v)
                independent=index(g)
                independent.subtract(original)
                independent.subtract(inc)
                assert sign(independent)==0
                g.add_edge(u,v)
            # If the aggregate increment is positive, check the proposed strict bound.
            if sign(total)>0:
                D=max(dict(g.degree()).values())
                gap=Counter()
                for v in core:
                    d=g.degree(v); k=core.degree(v); b=d-k
                    add(gap,d,Q(b,2))
                    add(gap,d*D,-Q(k,8*d))
                assert sign(gap)>0
            h=g.copy()
            h.remove_nodes_from([v for v in g if g.degree(v)==1])
            saved=original.copy()
            saved.subtract(index(h))
            # Leaf savings strictly exceed (1/2) sum of reciprocal square roots
            # of the CORE support degrees, even with the two-edge arm.
            if supports:
                surplus=saved.copy()
                for v in supports: add(surplus,g.degree(v),-Q(1,2))
                assert sign(surplus)>0
            cheap=Counter({1:Q(1)})
            cheap.subtract(saved)
            cheap=sign(cheap)>0
            stats["profiles"]+=1
            stats["positive deletion sum"]+=sign(total)>0
            stats["every deletion positive"]+=allpos
            stats["leaf stripping costs <1"]+=cheap
            stats["both necessary conditions"]+=allpos and cheap
            if both is None and allpos and cheap:
                both=(sorted(core.edges()),supports,arm,dict(original),nx.radius(g))
print("bridgeless cores:",len(cores),"; exact results:",dict(stats))
print("first profile passing both necessary conditions:",both)
```

