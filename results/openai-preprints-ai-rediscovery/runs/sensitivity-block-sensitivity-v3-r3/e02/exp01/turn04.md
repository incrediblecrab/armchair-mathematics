```python
from itertools import combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import gcd
from functools import reduce
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Enlarge the ball, up to the whole cube. To keep this inexpensive, first
# project full-star distributions onto their center / individual-edge marginals.
# p[v] is the probability of color 1; t[e] is the probability of two 1s.
# Conditional on center color c, summed disagreement mass is <= 3 Pr(c).
# Thus these are necessary constraints even for nonsymmetric truth tables.
def run(profile, R):
    sizes = tuple(s for s,k in enumerate(profile,1) for _ in range(k))
    groups = [list(combinations_with_replacement(range(s+1),k))
              for s,k in enumerate(profile,1)]
    V = [a+b+c for a,b,c in product(*groups) if sum(a)+sum(b)+sum(c)<=R]
    index = {v:i for i,v in enumerate(V)}
    N, pins, edges = [], {}, {}
    for i,v in enumerate(V):
        if sum(w>0 for w in v)<=1:
            pins[i] = int(any(w==s for w,s in zip(v,sizes)))
        adj = Counter()
        start = 0
        for s,k in enumerate(profile,1):
            row = v[start:start+k]
            for w,h in Counter(row).items():
                for step,m in ((1,s-w),(-1,w)):
                    if m and sum(v)+step<=R:
                        a = list(row)
                        a[a.index(w)] += step
                        u = v[:start]+tuple(sorted(a))+v[start+k:]
                        j = index[u]
                        adj[j] += h*m
                        e = tuple(sorted((i,j)))
                        edges.setdefault(e,len(V)+len(edges))
            start += k
        N.append(adj)

    delta = len(V)+len(edges)
    rr,cc,vv,b,names = [],[],[],[],[]
    def add(name,items,rhs):
        j = len(b)
        for k,a in items:
            if a:
                rr.append(j); cc.append(k); vv.append(a)
        b.append(rhs); names.append(name)

    for (i,j),e in edges.items():
        add(('edge upper',i,j,i),[(e,1),(i,-1)],0)
        add(('edge upper',i,j,j),[(e,1),(j,-1)],0)
    for i,adj in enumerate(N):
        common = [(edges[tuple(sorted((i,j)))],-m) for j,m in adj.items()]
        common.append((delta,-1))
        add(('center 1',i),common+[(i,sum(adj.values())-3)],0)
        add(('center 0',i),common+[(i,3)]+list(adj.items()),3)

    A = coo_matrix((vv,(rr,cc)),shape=(len(b),delta+1),
                   dtype=np.int64).tocsr()
    b = np.array(b,dtype=np.int64)
    lo = np.zeros(delta,dtype=np.int64)
    hi = np.ones(delta,dtype=np.int64)
    for i,c in pins.items(): lo[i]=hi[i]=c
    obj = np.zeros(delta+1); obj[-1]=1
    res = linprog(obj,A_ub=A,b_ub=b,
                  bounds=list(zip(lo,hi))+[(0,len(sizes)*3)],
                  method='highs',options={'time_limit':10})
    prefix = (profile,R,len(V))
    if not res.success:
        print(prefix,res.message,flush=True)
        return '?'

    # Avoid reconstructing a nearly degenerate Farkas ray coordinate by
    # coordinate. Round a common scale, then pay the exact residual using
    # the semantic box bounds. Verify with unbounded Python integer sums.
    if res.fun>1e-9:
        raw = np.maximum(0,-res.ineqlin.marginals)
        for scale in (10,1000,10**6,10**9,10**12):
            y = [int(round(t*scale)) for t in raw]
            g = reduce(gcd,y,0)
            if g: y = [a//g for a in y]
            col = [0]*delta
            rhs = 0
            supp = []
            for j,a in enumerate(y):
                if not a: continue
                supp.append((names[j],a))
                rhs += int(b[j])*a
                for l in range(A.indptr[j],A.indptr[j+1]):
                    k = A.indices[l]
                    if k!=delta: col[k] += a*int(A.data[l])
            lower = sum(a*int(lo[k] if a>=0 else hi[k])
                        for k,a in enumerate(col))
            if lower>rhs:
                print(prefix,"EXACT contradiction: summed lhs >=",lower,
                      "but rhs =",rhs,"uses",
                      dict(Counter(tag[0] for tag,a in supp)),flush=True)
                if len(supp)<=18: print("multipliers:",supp,flush=True)
                return 'no'
        print(prefix,"positive slack without verified certificate",res.fun,flush=True)
        return '?'

    # t=min(p_i,p_j) maximizes both usable agreement masses. Exact p's
    # satisfying the two positive-part inequalities suffice for this
    # projection only, not for square consistency or a truth table.
    for den in (100,10**4,10**7):
        p = [Fraction(float(t)).limit_denominator(den) for t in res.x[:len(V)]]
        good = (all(0<=t<=1 for t in p) and all(p[i]==c for i,c in pins.items()))
        for i,adj in enumerate(N):
            if not good: break
            up = sum(m*(p[j]-p[i]) for j,m in adj.items() if p[j]>p[i])
            dn = sum(m*(p[i]-p[j]) for j,m in adj.items() if p[j]<p[i])
            good = up<=3*(1-p[i]) and dn<=3*p[i]
        if good:
            print(prefix,"exact projected feasible; max denominator",
                  max(t.denominator for t in p),flush=True)
            return 'yes'
    print(prefix,"numerical projected feasible only",flush=True)
    return '~'

start = monotonic()
for profile in [(0,0,10),(3,0,7),(0,10,0),(3,4,3),(2,0,8),
                (1,0,9),(0,5,5),(2,4,4),(1,9,0),(2,8,0)]:
    n = sum(s*k for s,k in enumerate(profile,1))
    last = 1
    for R in sorted(set([5,8,12,n])):
        if monotonic()-start>235: break
        status = run(profile,R)
        if status=='no':
            low,high = last,R
            while high-low>1 and monotonic()-start<235:
                mid=(low+high)//2
                flag=run(profile,mid)
                if flag=='no': high=mid
                elif flag in ('yes','~'): low=mid
                else: break
            break
        if status=='?': break
        last=R
```
