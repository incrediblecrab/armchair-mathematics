```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Start with a cubic GP(k,2). On either face type, choose three ports
# and minimally erase incident edges to free all three. Every further
# edge deletion with the same ports inherits the certified lower bound.
def edge(u,v):
    return (min(u,v), max(u,v))

def family(k):
    E = {edge(2*i,2*((i+1)%k)) for i in range(k)}
    E |= {edge(2*i,2*i+1) for i in range(k)}
    E |= {edge(2*i+1,2*((i+2)%k)+1) for i in range(k)}
    for face in [(0,2,4,5,1), tuple(2*i+1 for i in range(0,k,2))]:
        G = [tuple(2*((a+b*(v//2))%k)+v%2 for v in range(2*k))
             for a in range(k) for b in (-1,1)]
        G = [g for g in G if {g[v] for v in face}==set(face)]
        for T in combinations(sorted(face),3):
            orbit = [tuple(sorted(g[v] for v in T)) for g in G]
            if min(orbit)!=T:
                continue
            stab = [g for g,t in zip(G,orbit) if t==T]
            seen = set()
            for chosen in product(*[sorted(e for e in E if v in e) for v in T]):
                D = set(chosen)
                if any(all(any(v in f for f in D-{e}) for v in T) for e in D):
                    continue
                key = min(tuple(sorted(edge(g[u],g[v]) for u,v in D)) for g in stab)
                if key not in seen:
                    seen.add(key)
                    yield T,key,E-set(key)

def rat(xs):
    vals = [F(float(x)).limit_denominator(10**6) for x in xs]
    d = lcm(*(x.denominator for x in vals))
    return d,[int(x*d) for x in vals]

def solve(n,T,edges):
    # Every independent set is a path. A state remembers blocked future
    # vertices and the parity so far, forgetting parity after the last port.
    nb = [0]*n
    for u,v in edges:
        nb[u] |= 1<<v
    states = {(0,0):0}
    arcs = []
    first = [0]
    nodes = 1
    for v in range(n):
        after = {}
        for (blocked,par),s in states.items():
            for take in range(1+(not (blocked>>v&1))):
                p = par ^ int(take and v in T)
                reward = p if v==T[-1] else 0
                state = ((blocked & ~(1<<v)) | (nb[v] if take else 0),
                         p if v<T[-1] else 0)
                if state not in after:
                    after[state] = nodes
                    nodes += 1
                arcs.append((s,after[state],v,take,reward))
        states = after
        first.append(len(arcs))
    assert len(states)==1
    sink = nodes-1

    pref,suff = [0]*nodes,[0]*nodes
    for s,t,v,h,_ in arcs:
        pref[t] = max(pref[t],pref[s]+h)
    for s,t,v,h,_ in reversed(arcs):
        suff[s] = max(suff[s],suff[t]+h)
    alpha = pref[sink]
    tight = 8*alpha==3*n
    if tight:
        arcs = [a for a in arcs if pref[a[0]]+a[3]+suff[a[1]]==alpha]

    row,col,data = [],[],[]
    for j,(s,t,v,h,_) in enumerate(arcs):
        row.append(s); col.append(j); data.append(1)
        if t!=sink:
            row.append(t); col.append(j); data.append(-1)
        if h:
            row.append(sink+v); col.append(j); data.append(1)
    A = coo_matrix((data,(row,col)),shape=(sink+n,len(arcs)),dtype=np.int64).tocsr()
    b = np.array([8]+[0]*(sink-1)+[3]*n,dtype=np.int64)
    obj = np.array([a[4] for a in arcs],dtype=np.int64)
    r = linprog(-obj,A_eq=A,b_eq=b/8,method="highs-ds")
    if not r.success:
        return None,(r.status,r.message)
    sel = np.flatnonzero(r.x>0)
    d,xx = rat(r.x[sel])
    e,yy = rat(-r.eqlin.marginals)
    # Check flow balances, demands, and the per-arc dual upper bounds
    # using unbounded integers, independently of solver tolerances.
    sums = [0]*(sink+n)
    val = 0
    for j,x in zip(sel,xx):
        s,t,v,h,c = arcs[j]
        assert x>=0
        sums[s] += x
        if t!=sink:
            sums[t] -= x
        if h:
            sums[sink+v] += x
        val += c*x
    assert all(8*x==d*int(y) for x,y in zip(sums,b))
    assert all(yy[s]-(yy[t] if t!=sink else 0)+h*yy[sink+v]>=e*c
               for s,t,v,h,c in arcs)
    value = F(val,d)
    assert value == F(8*yy[0]+3*sum(yy[sink:]),8*e)

    def witness():
        out = [[] for _ in range(nodes)]
        for j,x in zip(sel,xx):
            if x:
                s,t,v,h,_ = arcs[j]
                out[s].append([t,h<<v,x])
        ans = []
        while out[0]:
            path = []
            u,mask = 0,0
            while u!=sink:
                a = out[u][-1]
                path.append((u,a))
                u,bits,_ = a
                mask |= bits
            delta = min(a[2] for _,a in path)
            for u,a in path:
                a[2] -= delta
                if a[2]==0:
                    out[u].pop()
            ans.append((mask,delta))
        assert sum(x for _,x in ans)==d
        assert all(sum(x for s,x in ans if s>>v&1)*8==3*d for v in range(n))
        assert all(not (s>>u & s>>v & 1) for s,_ in ans for u,v in edges)
        assert F(sum(x for s,x in ans if sum((s>>v)&1 for v in T)%2),d)==value
        return d,ans
    return value,(tight,alpha,witness)

def run():
    start = monotonic()
    for k in (8,12,16,10,14,18,20,24,28,32):
        hist = Counter()
        best = None
        for T,D,E in family(k):
            val,result = solve(2*k,T,E)
            if val is None:
                print("MARGINAL LP FLAG",k,T,D,result,flush=True)
                return
            tight,alpha,wit = result
            hist[tight,val] += 1
            if best is None or val<best:
                best = val
                example = (T,D,alpha,wit())
            if val<F(1,8):
                print("EXACT STRICT HIT",k,val,example,flush=True)
                return
            if monotonic()-start>255:
                print("partial k",k,"by (tight,max odd)",
                      {(t,str(v)):c for (t,v),c in sorted(hist.items())},
                      "minimum",best,example,flush=True)
                return
        print("complete k",k,"by (tight,max odd)",
              {(t,str(v)):c for (t,v),c in sorted(hist.items())},
              "minimum",best,"(ports,deleted edges,alpha,(den,mask/mass pairs))",
              example,flush=True)

run()
```
