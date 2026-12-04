```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
import networkx as nx

@cache
def L(m, h):
    if h < 0:
        return 0
    if h >= m:
        return 1 << m
    return sum(comb(m, a) for a in range(h + 1))

def products(p, q, m):
    # n=p+q+2m+1. Equation (1.3), in cardinalities, including the spare bit.
    return [2 * L(p+2*s, s) * L(q+2*(m-s), m-s) for s in range(m+1)]

def cut(p, q, s, r, k):
    x, y, d = p+2*s, q+2*r, 2*k-1
    A, O = {}, {}  # new-only and old-only
    for i in range(min(s, d)+1):
        base = comb(d, i) * L(x-d, s-i)
        for e in (0, 1):
            t = r-k+i+e
            side = A if t > r else O
            for j in range(max(0, min(r,t)+1), min(y,max(r,t))+1):
                side[i,j,e] = base * comb(y,j)

    def conflict(u, v):
        i,j,e = u
        h,l,b = v
        return max(0,i+h-d) + e*b + max(0,y-j-l) < q

    # This injective matching is itself an exact min-cut certificate when
    # every new-only profile has strictly less weight than its matched neighbor.
    if not A:
        return A, O, [], [], 0, "empty"
    for (i,j,e), w in A.items():
        v = (d-i, 2*r+1-j, 1-e)
        if O.get(v, 0) <= w:
            break
        assert conflict((i,j,e), v)
    else:
        return A, O, [], [], sum(A.values()), "strict matching"

    S, T = -1, -2
    G = nx.DiGraph()
    G.add_nodes_from((S,T))
    aw = sum(A.values())
    for u,w in A.items():
        G.add_edge(S,u,capacity=w)
    for v,w in O.items():
        G.add_edge(v,T,capacity=w)
    for u in A:
        for v in O:
            if conflict(u,v):
                G.add_edge(u,v,capacity=aw+1)
    R = nx.algorithms.flow.preflow_push(G,S,T)
    flow = R.graph["flow_value"]

    # Largest source side of a minimum cut: detects nonempty tied splices too.
    reaches = {T}
    stack = [T]
    while stack:
        b = stack.pop()
        for a,edge in R.pred[b].items():
            if a not in reaches and edge["capacity"] > edge["flow"]:
                reaches.add(a)
                stack.append(a)
    add = sorted(u for u in A if u not in reaches)
    drop = sorted(v for v in O if any(conflict(u,v) for u in add))
    assert aw-flow == sum(A[u] for u in add)-sum(O[v] for v in drop)
    return A, O, add, drop, flow, "flow"

def verify(p,q,s,r,k,add,drop):
    # Independent cardinality and pair certificate for the reconstructed family.
    x,y,d = p+2*s,q+2*r,2*k-1
    add,drop = set(add),set(drop)
    count,top = 0,[]
    for i in range(min(s,d)+1):
        for e in (0,1):
            js = [j for j in range(y+1) if
                  ((j <= r and (i,j,e) not in drop) or (i,j,e) in add)]
            if js:
                count += comb(d,i)*L(x-d,s-i)*sum(comb(y,j) for j in js)
                top.append((i,max(js),e))
    omit = min(max(0,i+h-d)+e*b+max(0,y-j-l)
               for i,j,e in top for h,l,b in top)
    assert omit >= q and x-2*s >= p
    return count, omit

cases = {(p,q,m) for p in range(2,11) for q in range(2,11)
         for m in range(1,21)}
cases.update((p,q,m) for p in (2,3,4,6,9,16,32,64)
             for q in (2,3,4,6,9,16,32,64)
             for m in (8,16,24,32,48,72,100,150))
stats = Counter()
by_k = Counter()
nearest = None
examples = {}
for p,q,m in sorted(cases, key=lambda a:(a[2],a[0],a[1])):
    vals = products(p,q,m)
    B = max(vals)
    for s,val in enumerate(vals):
        if val != B:
            continue
        r = m-s
        for k in (1,2,3,4,5,6,8):
            if 2*k-1 > p+2*s or (p,q,s,r,k)==(2,2,9,9,2):
                continue
            A,O,add,drop,flow,method = cut(p,q,s,r,k)
            aw,ow = sum(A.values()),sum(O.values())
            gain = aw-flow
            par = (p,q,s,r,k)
            stats[method] += 1
            by_k[k] += 1
            if add and not gain:
                stats["nonempty tied optimum"] += 1
            if aw and ow:
                ratio = Fraction(aw,ow)
                if nearest is None or ratio > nearest[0]:
                    nearest = ratio,par,aw,ow
            if ((method=="flow" and k>=3 and aw and "flow" not in examples)
                    or par==(3,3,8,8,4) or (add and "tie" not in examples)):
                name = "tie" if add else ("balanced" if par==(3,3,8,8,4) else "flow")
                examples[name] = (par,B,len(A),len(O),aw,ow,flow,len(add))
            if gain > 0:
                count,omit = verify(p,q,s,r,k,add,drop)
                assert count == B+gain
                print("COUNTEREXAMPLE (p,q,s,r,k)",par,"n",p+q+2*m+1,
                      "size",count,"best product",B,"gain",gain,
                      "min common omissions",omit,"X intersection lower bound",p,
                      "all product sizes",vals,"add",add,"drop",drop,flush=True)
                raise SystemExit
print("No positive gains. Parameter triples:",len(cases),
      "cuts:",sum(by_k.values()),"by k:",dict(sorted(by_k.items())))
print("Certificate types and ties:",dict(stats))
print("Examples (p,q,s,r,k), B in sets, #new-only, #old-only, new weight, old weight, mincut, #added:",examples)
print("Largest full-swap new-only/old-only weight ratio:",nearest)
```
