```python
from pathlib import Path
import sys, itertools
from collections import Counter
from fractions import Fraction as F

work = Path("fourcut-vc2bqa5l").resolve()
sys.path.insert(0, str(work))
from fourcut import core, ports, piece, integers
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Can a core piece absorb *every* exterior law with terminal marginals 3/8?
# If so, one exact joint-LP certificate per boundary-polytope vertex covers
# arbitrarily many joins, without having to prescribe a coloring on the core.
def basic_law(B):
    rows = [[F(1) for m in B]+[F(8)]]
    rows += [[F((m >> i) & 1) for m in B]+[F(3)] for i in range(4)]
    for j in range(5):
        h = next((h for h in range(j,5) if rows[h][j]), None)
        if h is None:
            return None
        rows[h],rows[j] = rows[j],rows[h]
        t = rows[j][j]
        rows[j] = [v/t for v in rows[j]]
        for k in range(5):
            if k != j and rows[k][j]:
                t = rows[k][j]
                rows[k] = [v-t*w for v,w in zip(rows[k],rows[j])]
    x = [F(0)]*16
    for m,row in zip(B,rows):
        x[m] = row[-1]
    return tuple(x) if min(x)>=0 else None

laws = sorted({x for B in itertools.combinations(range(16),5)
               if (x := basic_law(B)) is not None})
assert len(laws)==130
assert all(sum(y)==8 and all(sum(y[m] for m in range(16) if m>>i&1)==3
                             for i in range(4)) for y in laws)
print("Exact exterior vertices:",len(laws),flush=True)

G = core()
_,emb = nx.check_planarity(G)
for edge in [(0,1),(0,12),(12,13)]:
    p = ports(emb,edge)
    vs,cols = piece(G,edge,p)
    n = len(vs)
    masks = sorted({s for s,I in cols})
    pairs = [(s,t) for s in masks for t in range(16) if not s&t]
    rr,cc,vv = [],[],[]
    def put(row,col,val):
        rr.append(row); cc.append(col); vv.append(val)
    for j,(s,I) in enumerate(cols):
        for i in I:
            put(i,j,-1)
        put(n+s,j,1)
    for j,(s,t) in enumerate(pairs,len(cols)):
        put(n+s,j,-1)
        put(n+16+t,j,1)
    h = len(cols)+len(pairs)
    for i in range(n):
        put(i,h,1)
    M = coo_matrix((vv,(rr,cc)),shape=(n+32,h+1)).tocsr()
    c = np.zeros(h+1); c[-1] = -1
    ub,eq = M[:n],M[n:]
    optima = Counter()
    failures = []
    for y in laws:
        res = linprog(c,A_ub=ub,b_ub=np.zeros(n),A_eq=eq,
                      b_eq=np.r_[np.zeros(16),np.array(y,dtype=float)],
                      method="highs-ds")
        if not res.success:
            raise RuntimeError(res.message)
        x,d = integers(res.x)
        assert min(x)>=0
        cover = [0]*n
        left,right = [0]*16,[0]*16
        for j,(s,I) in enumerate(cols):
            if x[j]:
                left[s] += x[j]
                for i in I:
                    cover[i] += x[j]
        for j,(s,t) in enumerate(pairs,len(cols)):
            left[s] -= x[j]
            right[t] += x[j]
        assert not any(left) and all(right[t]==d*y[t] for t in range(16))
        r = F(x[-1],d)
        assert min(cover)>=x[-1]

        # Exact dual upper bound for this prescribed exterior law.
        w,_ = integers(-res.ineqlin.marginals)
        assert min(w)>=0 and sum(w)>0
        a = [-1]*16
        for s,I in cols:
            a[s] = max(a[s],sum(w[i] for i in I))
        upper = sum(y[t]*max(a[s] for s in masks if not s&t)
                    for t in range(16))/sum(w)
        assert r==upper
        optima[r]+=1
        if r<3:
            failures.append((r,[(t,str(v)) for t,v in enumerate(y) if v]))
    print("Edge",edge,"ports",p,"histogram of exact best marginals (units 1/8):",
          {str(k):v for k,v in sorted(optima.items())},flush=True)
    print("Nonextendible abstract vertices:",len(failures),
          "worst example:",min(failures) if failures else None,flush=True)
```
