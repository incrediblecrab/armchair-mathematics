```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
import networkx as nx

@cache
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

@cache
def L(n, j):
    if j < 0:
        return 0
    if j >= n:
        return 1 << n
    return L(n, j-1) + C(n, j)

def product_sizes(p, q, m):
    return [2*L(p+2*s, s)*L(q+2*(m-s), m-s) for s in range(m+1)]

def conflict(a, b, d, y, q):
    i,j,e = a
    h,l,f = b
    return max(0,i+h-d) + e*f + max(0,y-j-l) < q

def solve(p,q,s,r,k,limit):
    # Return either an upper bound <= limit, or the exact optimum gain.
    x,y,d = p+2*s,q+2*r,2*k-1
    row = [C(d,i)*L(x-d,s-i) for i in range(min(s,d)+1)]
    bands = [(i,e,min(y,r-k+i+e)) for e in (0,1)
             for i in range(k+1-e,len(row))]
    aw = sum(row[i]*(L(y,hi)-L(y,r)) for i,e,hi in bands)
    if aw <= limit:
        return "all additions bound", aw, None
    A = {(i,j,e): row[i]*C(y,j) for i,e,hi in bands for j in range(r+1,hi+1)}
    assert sum(A.values()) == aw
    used = {}
    uncovered = {}
    for u,w in A.items():
        i,j,e = u
        h,l,f = v = (d-i,2*r+1-j,1-e)
        cap = row[h]*C(y,l) if 0 <= h < len(row) and l >= 0 else 0
        if cap:
            assert l <= r and l > r-k+h+f and conflict(u,v,d,y,q)
            used[v] = min(w,cap)
        if w > cap:
            uncovered[u] = w-cap
    ub = sum(uncovered.values())
    if ub <= limit:
        return "reflected matching",ub,None
    O = {(i,j,e): row[i]*C(y,j) for i in range(len(row)) for e in (0,1)
         for j in range(max(0,r-k+i+e+1),r+1)}
    # Complete as much of the partial matching as possible without rerouting.
    free = {v:w-used.get(v,0) for v,w in O.items() if w>used.get(v,0)}
    for u,w in sorted(uncovered.items(),key=lambda z:(z[0][1],-z[0][0])):
        for v in list(free):
            if conflict(u,v,d,y,q):
                a = min(w,free[v])
                ub -= a
                w -= a
                free[v] -= a
                if free[v] == 0:
                    del free[v]
                if ub <= limit:
                    return "extended matching",ub,None
                if w == 0:
                    break
    G = nx.DiGraph()
    S,T = -1,-2
    G.add_nodes_from((S,T))
    for u,w in A.items():
        G.add_edge(S,u,capacity=w)
    for v,w in O.items():
        G.add_edge(v,T,capacity=w)
    for u in A:
        for v in O:
            if conflict(u,v,d,y,q):
                G.add_edge(u,v,capacity=aw+1)
    cost,(side,_) = nx.minimum_cut(G,S,T,flow_func=nx.algorithms.flow.preflow_push)
    add = sorted(u for u in A if u in side)
    drop = sorted(v for v in O if any(conflict(u,v,d,y,q) for u in add))
    gain = sum(A[u] for u in add)-sum(O[v] for v in drop)
    assert gain == aw-cost and 0 <= gain <= ub
    return "exact cut",gain,(add,drop,aw-sum(O.values()),aw,cost)

def verify(p,q,s,r,k,add,drop):
    # Rebuild from scratch. Setting the private part of X entirely occupied
    # realizes zero common omissions there for any pair of remaining profiles.
    x,y,d = p+2*s,q+2*r,2*k-1
    add,drop = set(add),set(drop)
    count,tops = 0,[]
    for i in range(min(d,s)+1):
        for e in (0,1):
            js = [j for j in range(y+1) if
                  (j<=r and (i,j,e) not in drop) or (i,j,e) in add]
            if js:
                tops.append((i,max(js),e))
                count += comb(d,i)*sum(comb(x-d,b) for b in range(min(x-d,s-i)+1))*sum(comb(y,j) for j in js)
    omissions = min(max(0,i+h-d)+e*f+max(0,y-j-l)
                    for i,j,e in tops for h,l,f in tops)
    assert omissions >= q and x-2*s == p
    return count,omissions

# All splits, not only product maximizers, and all nonvacuous overlap sizes.
# The seven calibration triples are solved for the exact gain even when the
# old product is suboptimal. This distinguishes a local gain from a disproof.
cal = {(2,2,16),(2,8,16),(8,2,16),(3,12,20),(12,3,20),(16,16,24),(5,32,24)}
cases = {(p,q,m) for p in range(2,9) for q in range(2,9) for m in range(1,23)}
cases |= {(p,q,m) for p,q in [(2,16),(16,2),(3,40),(40,3),(8,32),(32,8),
                                (2,2),(7,7),(32,32),(128,128),(31,128),(128,31),
                                (128,512),(512,128),(499,500),(500,499)]
          for m in (12,24,36,48)}
cases |= cal
methods, calibration = Counter(), Counter()
nearest = None
best_mixed = None
max_k = 0
for p,q,m in sorted(cases,key=lambda t:(t[2],t[0],t[1])):
    vals = product_sizes(p,q,m)
    B = max(vals)
    for s,old in enumerate(vals):
        r = m-s
        for k in range(1,s+1):
            par = (p,q,s,r,k)
            if par == (2,2,9,9,2):
                continue
            max_k = max(max_k,k)
            exact = (p,q,m) in cal
            method,value,wit = solve(*par,0 if exact else B-old)
            methods[method] += 1
            if value > B-old:
                assert wit is not None
                add,drop,newdelta,aw,cost = wit
                size,omissions = verify(*par,add,drop)
                assert size == old+value
                print("COUNTEREXAMPLE (p,q,s,r,k)",par,"n",p+q+2*m+1,
                      "size",size,"B",B,"old",old,"products",vals,
                      "min common omissions",omissions,"intersection lower bound",p,
                      "add",add,"drop",drop,flush=True)
                raise SystemExit
            if exact:
                calibration["total"] += 1
                if value:
                    assert wit is not None
                    add,drop,newdelta,aw,cost = wit
                    desc = (Fraction(old+value,B),par,old,old+newdelta,old+value,B,aw,cost)
                    calibration["beats old"] += 1
                    if nearest is None or desc[0] > nearest[0]:
                        nearest = desc
                    if value > max(0,newdelta):
                        calibration["beats both caps"] += 1
                        if best_mixed is None or desc[0] > best_mixed[0]:
                            best_mixed = desc
print("No counterexample.",len(cases),"triples;",sum(methods.values()),
      "splices; max k",max_k,"certificate methods",dict(methods))
print("Calibration:",dict(calibration))
print("Records: (splice/B, (p,q,s,r,k), old, new, best splice, best product, new-only weight, cut)")
print("Closest local improvement:",nearest)
print("Closest improvement over both caps:",best_mixed)
```
