```python
from itertools import combinations, product
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Extend the six edge directions by the three lines between midpoints of
# opposite edges. For partition ij|kl the latter base has coordinates
# (x_i+x_k,x_i+x_l), each in [0,1]. Its n-grid squares use precisely the
# pair-sum hyperplanes already present in the edge-projection triangulation.
pairs = list(combinations(range(4),2))
def ix(i,j):
    return pairs.index(tuple(sorted((i,j))))
cp = [pairs.index(tuple(k for k in range(4) if k not in p)) for p in pairs]
cuts = [(ix(0,k),ix(0,l)) for i,j in pairs[:3]
        for k,l in [tuple(k for k in range(4) if k not in (i,j))]]

def model(n):
    cells = [(s,i,j,h) for s in range(6) for i in range(n)
             for j in range(n-i) for h in range(1+(i+j+1<n))]
    cells += [(6+s,i,j,0) for s in range(3) for i in range(n) for j in range(n)]
    ids = {c:k for k,c in enumerate(cells)}
    cols = []
    for r in (1,2,3):
        signs = ([p + tuple(1-p[cp[k]] for k in (3,4,5))
                  for p in product((0,1),repeat=3)] if r==2 else [(int(r==3),)*6])
        for x in range(n-r+1):
            for y in range(n-r+1-x):
                for z in range(n-r+1-x-y):
                    a = (x,y,z,n-r-x-y-z)
                    for h in signs:
                        g = [a[i]+a[j]+h[s] for s,(i,j) in enumerate(pairs)]
                        cols.extend(ids[s,a[i],a[j],h[s]] for s,(i,j) in enumerate(pairs))
                        cols.extend(ids[6+s,g[i],g[j],0] for s,(i,j) in enumerate(cuts))
    M = coo_matrix((np.ones(len(cols)),(np.repeat(np.arange(len(cols)//9),9),cols)),
                   shape=(len(cols)//9,len(cells))).tocsr()
    return cells,M

# For unit diameter, normalized cost per tile = 1/(n² * transformed
# axis-vector length), with axis vector either a full edge or the difference
# between the two edge midpoints. Independently setting lengths to 1 is a
# relaxation. Also test actual disphenoids with opposite edge pair 01,23
# of length r and the four crossing edges of length 1.
for n in (2,4,6,8,10,12):
    cells,M = model(n)
    ss = np.array([s for s,*_ in cells])
    for name,r in [('relax',None),('regular',1),('pinched',.4)]:
        lengths = (np.ones(9) if r is None else
                   np.r_[[r if cp[s] in (0,5) else 1 for s in range(6)],
                         np.sqrt(1-r*r/2),r/np.sqrt(2),r/np.sqrt(2)])
        costs = 1/lengths[ss]
        lp = linprog(costs,A_ub=-M,b_ub=-np.ones(M.shape[0]),bounds=(0,None),method='highs')
        assert lp.success
        print(n,name,"LP ratio",round(lp.fun/n**2,10),
              "positive midpoint weight",round(lp.x[ss>=6].sum(),5))
        if r is not None and lp.fun < n*n/2-1e-6 and n<=8:
            ip = milp(costs,integrality=np.ones(len(cells)),bounds=Bounds(0,1),
                      constraints=[LinearConstraint(M,1,np.inf),
                                   LinearConstraint(costs[None,:],0,n*n/2-1e-6)],
                      options={'time_limit':15})
            if ip.x is not None:
                v = np.rint(ip.x).astype(int)
                assert np.min(M@v)>=1
                print("INTEGER",costs@v/n**2,[(s,sum(v[ss==s])) for s in range(9)])
            else:
                print("integer search:",ip.message)
```

