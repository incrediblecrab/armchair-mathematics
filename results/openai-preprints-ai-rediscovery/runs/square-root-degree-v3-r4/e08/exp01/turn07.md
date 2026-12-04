```python
import itertools, math
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Certify the remaining ceilings exactly. Floating point only proposes a
# split or a dual vector. Each leaf must pass an independent rational check.
for v, degrees in [(6, [9]), (7, [11, 13])]:
    edges = list(itertools.combinations(range(v), 2))
    eid = {e:i for i,e in enumerate(edges)}
    m = len(edges)
    C = [math.comb(m,k) for k in range(m+1)]
    P = np.array([[1 << eid[tuple(sorted((p[i],p[j])))] for i,j in edges]
                  for p in itertools.permutations(range(v))], dtype=np.int32)
    allowed = [{0} for _ in C]
    orbit_total = [0 for _ in C]
    for g in nx.graph_atlas_g():
        if len(g) != v: continue
        E = [eid[tuple(sorted(e))] for e in g.edges()]
        images = np.bitwise_or.reduce(P[:,E], axis=1, initial=0)
        size = len(np.unique(images))
        k = len(E)
        allowed[k].update([z+size for z in allowed[k]])
        orbit_total[k] += size
    assert orbit_total == C
    allowed = [np.array(sorted(a)) for a in allowed]

    for d in degrees:
        # s_k is the mean sign on layer k, a polynomial of degree <= d.
        # R[k,j] interpolates s_k from s_{nodes[j]}.
        nodes = [round(m*i/d) for i in range(d+1)]
        R = [[math.prod(Q(k-b,a-b) for b in nodes if b != a)
              for a in nodes] for k in range(m+1)]
        weight = [Q(c*(m+1-2*k), 1<<m) for k,c in enumerate(C)]
        objR = [sum(w*r[j] for w,r in zip(weight,R)) for j in range(d+1)]
        B = np.array([[math.comb(k,j)*math.comb(m-k,d-j)/C[d]
                       if j<=k and d-j<=m-k else 0
                       for j in range(d+1)] for k in range(m+1)])
        A = np.vstack([B,-B])
        obj = np.array(weight,dtype=float) @ B
        softA = np.column_stack((A,-np.ones(len(A))))
        # N=2^m L is integer. Reaching cut is equivalent to strict crossing.
        cut = Q(math.isqrt(d*(1<<(2*m)))+1,1<<m)
        def certify(lp, infeasible, lo, hi):
            y = -lp.ineqlin.marginals
            w = [Q(float(a-b)).limit_denominator(10**9)
                 for a,b in zip(y[:m+1],y[m+1:])]
            target = [0]*(d+1) if infeasible else objR
            # Make the representation of the target functional EXACT.
            resid = [target[j]-sum(t*r[j] for t,r in zip(w,R) if t)
                     for j in range(d+1)]
            for k,t in zip(nodes,resid): w[k] += t
            bound = sum(t*(Q(2*int((hi if t>=0 else lo)[k]),C[k])-1)
                        for k,t in enumerate(w) if t)
            if infeasible: assert bound < 0, bound  # 0 <= bound impossible
            else: assert bound < cut, (bound,cut)
            return bound

        stack = [(np.zeros(m+1,dtype=int), np.array(C))]
        bounded, empty, splits = [], 0, 0
        while stack:
            lo,hi = stack.pop()
            rhs = np.r_[2*hi/C-1, 1-2*lo/C]
            lp = linprog(-obj,A_ub=A,b_ub=rhs,bounds=(None,None),method='highs')
            if lp.status == 2:
                soft = linprog([0]*(d+1)+[1],A_ub=softA,b_ub=rhs,
                               bounds=[(None,None)]*(d+1)+[(0,None)],method='highs')
                assert soft.success
                certify(soft,True,lo,hi)
                empty += 1
                continue
            assert lp.success
            if -lp.fun < float(cut)-1e-8:
                bounded.append(certify(lp,False,lo,hi))
                continue
            X = (1+B@lp.x)*C/2
            choices = []
            for k,(x,a) in enumerate(zip(X,allowed)):
                i = np.searchsorted(a,x)
                if i==0 or i==len(a): continue
                l,u = int(a[i-1]),int(a[i])
                gap = min(x-l,u-x)
                if gap>1e-6: choices.append((gap/C[k],k,l,u))
            assert choices, (v,d,X)
            _,k,l,u = max(choices)
            assert not np.any((allowed[k]>l)&(allowed[k]<u))
            assert lo[k]<=l<u<=hi[k]
            h = hi.copy(); h[k]=l
            b = lo.copy(); b[k]=u
            stack.extend([(lo,h),(b,hi)])
            splits += 1
        assert len(bounded)+empty == splits+1
        bmax = max(bounded)
        print('vertices, degree, splits, rationally bounded, rationally empty:',
              v,d,splits,len(bounded),empty)
        print('rigorous upper bound rounded UP to 1/10000000:',
              Q(math.ceil(bmax*10**7),10**7), 'squared strictly below degree:', bmax*bmax<d)
```
