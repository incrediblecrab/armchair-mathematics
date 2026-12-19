```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial
import networkx as nx

# Can the adjacent-cohort comparisons be proved by transporting endpoint
# mass from balanced column heights to more dominant column heights?
# Test integer transport on the dominance poset, not just its two means.
N = 24

@lru_cache(None)
def children(p):
    return tuple(p[:i]+(a+1,)+p[i+1:] for i,a in enumerate(p)
                 if i==0 or p[i-1]>a)

@lru_cache(None)
def transfers(p):
    # Every upward unit transfer in dominance order, at fixed width.
    out = set()
    for i in range(len(p)):
        for j in range(i+1,len(p)):
            if p[j]>1:
                z = list(p)
                z[i] += 1
                z[j] -= 1
                out.add(tuple(sorted(z,reverse=True)))
    return tuple(out)

def advance(v):
    w = defaultdict(int)
    for p,f in v.items():
        for t in children(p):
            w[t] += f
    return dict(w)

rows = [{0:{():1}}]
for s in range(1,N+2):
    old = rows[-1]
    row = {}
    for k in range(1,s+1):
        block = advance(old.get(k,{}))
        for p,f in old.get(k-1,{}).items():
            t = p+(1,)
            block[t] = block.get(t,0)+f
        row[k] = block
    assert sum(x*x for v in row.values() for x in v.values())==factorial(s)
    rows.append(row)

counts = defaultdict(Counter)
first = {}
def rec(label,z,key,detail=None):
    counts[label][(z>0)-(z<0)] += 1
    if z<0 and (label not in first or key<first[label][0]):
        first[label] = key,z,detail

for k in range(2,N+1):
    cohorts = {}
    for s in range(k,N+1):
        cohorts = {r:advance(e) for r,e in cohorts.items()}
        cohorts[s] = {p+(1,):f for p,f in rows[s-1][k-1].items()}
        v = rows[s][k]
        gu = {p:rows[s+1][k+1][p+(1,)]-f for p,f in v.items()}
        qu = {p:s*rows[s-1][k-1][p[:-1]]-f if p[-1]==1 else 0
              for p,f in v.items()}
        edges = [(p,t) for p in v for t in transfers(p)]
        for p,t in edges:
            rec("g/f decreases along upward transfers",gu[p]*v[t]-gu[t]*v[p],
                (s,k,p,t))
            rec("q/f increases along upward transfers",qu[t]*v[p]-qu[p]*v[t],
                (s,k,p,t))
        for r in range(k,s):
            e,ee = cohorts[r],cohorts[r+1]
            hr = sum(v[p]*x for p,x in e.items())
            hn = sum(v[p]*x for p,x in ee.items())
            # Likelihood ratio e_{r+1}(p)/e_r(p), checked by cross-products.
            worst = min(((ee.get(t,0)*e.get(p,0)-ee.get(p,0)*e.get(t,0),p,t)
                         for p,t in edges),default=(0,None,None))
            rec("monotone likelihood ratio on every transfer (per comparison)",
                worst[0],(s,k,r),worst[1:])
            balance = {p:v[p]*(hn*e.get(p,0)-hr*ee.get(p,0)) for p in v}
            assert sum(balance.values())==0
            need = sum(max(0,x) for x in balance.values())
            if not need:
                rec("upward integer transport: negative=failed, zero=identical",0,
                    (s,k,r))
                continue
            G = nx.DiGraph()
            for p,t in edges:
                G.add_edge(p,t,capacity=need+1)
            for p,x in balance.items():
                if x>0:
                    G.add_edge("src",p,capacity=x)
                elif x<0:
                    G.add_edge(p,"dst",capacity=-x)
            val,(side,_) = nx.minimum_cut(G,"src","dst")
            if val != need:
                upset = tuple(sorted(p for p in side if isinstance(p,tuple)))
                assert sum(balance[p] for p in upset)==need-val
                rec("upward integer transport: negative=failed, zero=identical",
                    val-need,(s,k,r),upset)
            else:
                rec("upward integer transport: negative=failed, zero=identical",
                    1,(s,k,r))

print("All adjacent first-hit cohorts k<=r<s, 2<=k<=s<=",N)
for label,c in counts.items():
    print(label, "(negative,zero,positive)",tuple(c[i] for i in (-1,0,1)),
          "first negative",first.get(label))
```
