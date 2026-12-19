```python
from math import comb, gcd
from collections import Counter
import networkx as nx

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def L(n,j):
    return sum(comb(n,l) for l in range(min(n,j)+1))

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

# On the ray p=a*T, q=b*T+delta with a/b=s/(r+1), the old
# split and its (s-1,r+1) neighbor have identical leading counts.
# At delta=0 their next-leading coefficients also agree.
# Certify whole infinite rays using the nonnegative basis C(T-T0,h).
def ray(m,s,delta):
    r = m-s
    g = gcd(s,r+1)
    a,b = s//g,(r+1)//g
    T0 = max(2,(s+1-delta+b-1)//b)
    ps = [a*t for t in range(T0,T0+m+1)]
    qs = [b*t+delta for t in range(T0,T0+m+1)]
    prods = [newton([2*L(p+2*u,u)*L(q+2*(m-u),m-u)
                     for p,q in zip(ps,qs)]) for u in range(m+1)]
    old = prods[s]
    D = [[h-v for h,v in zip(P,old)] for P in prods]
    assert D[s-1][-1] == 0
    if delta == 0:
        assert D[s-1][-2] == 0
    opt = [u for u,P in enumerate(prods)
           if all(all(x>=y for x,y in zip(P,Q)) for Q in prods)]
    if s in opt:
        stats["rays with old product certified optimal"] += 1
    stats["rays"] += 1
    for k in range(1,s+1):
        d = 2*k-1
        A = [(i,j,e) for i in range(min(d,s)+1) for e in (0,1)
             for j in range(r+1,r-k+i+e+1)]
        O = [(i,j,e) for i in range(min(d,s)+1) for e in (0,1)
             for j in range(max(0,r-k+i+e+1),r+1)]
        rows = {i:[comb(d,i)*L(p+2*s-d,s-i) for p in ps]
                for i in range(min(d,s)+1)}
        levels = {j:[C(q+2*r,j) for q in qs] for _,j,_ in A+O}
        def weights(side):
            return [newton([x*y for x,y in zip(rows[i],levels[j])])
                    for i,j,e in side]
        wa,wo = weights(A),weights(O)
        assert all(min(w)>=0 for w in wa+wo)
        # min common omissions < q iff the shared-block contribution
        # is below BOTH q and j+l-2r. Edges at q(T0) persist for all T.
        adj = [[v for v,(h,l,f) in enumerate(O)
                if max(0,i+h-d)+e*f < min(qs[0],j+l-2*r)]
               for i,j,e in A]
        def deficit(W,V,with_cut=False):
            total = sum(W)
            if not total:
                return 0,[]
            free = V.copy()
            left = W.copy()
            for u,(i,j,e) in enumerate(A):
                v = oi.get((d-i,2*r+1-j,1-e))
                if v is not None and free[v] and v in adj[u]:
                    x = min(free[v],left[u])
                    free[v] -= x
                    left[u] -= x
            for u in order:
                if left[u]:
                    for v in adj[u]:
                        x = min(left[u],free[v])
                        left[u] -= x
                        free[v] -= x
                        if not left[u]:
                            break
            if not any(left):
                return 0,[]
            na = len(A)
            G = nx.DiGraph()
            G.add_nodes_from((-1,-2))
            for u,w in enumerate(W):
                if w:
                    G.add_edge(-1,u,capacity=w)
                    for v in adj[u]:
                        if V[v]:
                            G.add_edge(u,na+v,capacity=total+1)
            for v,w in enumerate(V):
                if w:
                    G.add_edge(na+v,-2,capacity=w)
            cost,(src,_) = nx.minimum_cut(G,-1,-2,flow_func=nx.algorithms.flow.preflow_push)
            return total-cost, [u for u,w in enumerate(W) if w and u in src] if with_cut else []
        oi = {v:l for l,v in enumerate(O)}
        order = sorted(range(len(A)),key=lambda u:len(adj[u]))
        H = [deficit([w[h] for w in wa],[w[h] for w in wo])[0] for h in range(m+1)]
        # For any one splice, its gain coefficient at h is at most H[h].
        # The competing product below must be a SINGLE split for every h.
        dominators = [u for u in range(m+1) if all(x>=v for x,v in zip(D[u],H))]
        stats["ray/splices"] += 1
        if dominators:
            stats["certified all T"] += 1
            if max(H)==0:
                stats["old alone suffices"] += 1
            else:
                stats["other split needed for coefficient bound"] += 1
            if s in opt:
                stats["certified splices at optimal old"] += 1
            if m==20 and s==10 and delta==0 and k==4:
                print("Infinite certificate example (m,s,r,k,a,b,delta,T0):",
                      (m,s,r,k,a,b,delta,T0),"product maximizers certified:",opt,
                      "coefficient cut deficits:",H,"new-only constant and leading nonzero coefficients:",
                      [(h,sum(w[h] for w in wa)) for h in (0,m+1-k)])
            continue
        stats["inconclusive rays/splices"] += 1
        if len(undecided)<12:
            undecided.append((m,s,k,a,b,delta,T0,opt,[h for h,z in enumerate(H) if z]))
        for t in (0,1,4,32,256):
            c = [C(t,h) for h in range(m+1)]
            def val(w):
                return sum(x*y for x,y in zip(w,c))
            W,V = list(map(val,wa)),list(map(val,wo))
            gain,add = deficit(W,V,True)
            vals = list(map(val,prods))
            stats["finite checks on inconclusive rays"] += 1
            if vals[s]+gain > max(vals):
                p,q = a*(T0+t),b*(T0+t)+delta
                x,y = p+2*s,q+2*r
                drop = {v for u in add for v in adj[u]}
                add = {A[u] for u in add}
                drop = {O[v] for v in drop}
                profiles = [(i,j,e) for i in range(min(s,d)+1) for e in (0,1)
                            for j in range(y+1) if (j<=r and (i,j,e) not in drop) or (i,j,e) in add]
                count = sum(comb(d,i)*L(x-d,s-i)*comb(y,j) for i,j,e in profiles)
                tops = {(i,e):j for i,j,e in profiles}
                om = min(max(0,i+h-d)+e*f+max(0,y-j-l)
                         for (i,e),j in tops.items() for (h,f),l in tops.items())
                actual = [2*L(p+2*u,u)*L(q+2*(m-u),m-u) for u in range(m+1)]
                assert count==vals[s]+gain and vals==actual and om>=q and x-2*s==p
                print("COUNTEREXAMPLE (p,q,s,r,k)",(p,q,s,r,k),"n",x+y+1,
                      "size",count,"products",vals,"min common omissions",om,
                      "added",sorted(add),"dropped",sorted(drop),flush=True)
                raise SystemExit

stats,undecided = Counter(),[]
for m in (4,8,12,20,28):
    for s in sorted({1,2,m//4,m//2,3*m//4,m-2,m-1,m}):
        for delta in (-1,0,1):
            ray(m,s,delta)
print("Infinite-ray and finite certificates:",dict(stats))
print("First inconclusive coefficient bounds (m,s,k,a,b,delta,T0,opt,positive deficit indices):",undecided)
```
