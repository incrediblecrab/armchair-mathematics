```python
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
import sympy as s

b, n, u, v = s.symbols("b n u v")
# Monomial order: b*n^2, n^2, b*n, n, b, 1.
mon = (b*n*n, n*n, b*n, n, b, 1)
tables = {
    "square/0": [(1021875,-1021875,0,5109375,0,0),
                 (8275910,-3474360,-16884125,24160550,1356750,273425),
                 (5973470,-15500,-21619030,4678550,917770,203420)],
    "square/1,2": [(1021875,-1021875,0,5109375,0,0),
                   (8275910,-3474360,-16884125,24159300,1358000,273425),
                   (5973470,-15500,-21619030,4675500,920820,203420)],
    "split": [(27625000,-27625000,533203125,138125000,0,2666015625),
              (311592755,-152487755,3960301250,966538775,40820000,7177305025),
              (284120000,-2255245,1990671675,338525500,65449855,2495273405)],
    "nonsplit": [(25125000,-25125000,484375000,125625000,0,2421875000),
                 (286226196,-140576196,3637126750,889861605,37396125,6635927880),
                 (262545000,-2171304,1853038250,316635125,61155721,2322844520)]
}
G = {k:[sum(i*j for i,j in zip(c,mon)) for c in tab] for k,tab in tables.items()}
for name,(a,c,d) in G.items():
    cert = s.Poly((2*c-4*a-d).subs({b:2+u,n:5+v}),u,v)
    coeff = [int(cert.coeff_monomial(m)) for m in (1,v,v*v,u,u*v,u*v*v)]
    print(name, "-4*gamma(-1/2) in (1,v,v^2,u,uv,uv^2):", coeff, flush=True)
    assert min(coeff)>0

# Check the rank-five core independently, using individual subspaces
# and the augmented recursion 4.6/4.7 instead of flag h-vectors.
P = np.array([(0,)*i+(1,)+z for i in range(5) for z in product(range(5),repeat=4-i)])
m = len(P)
ids = {tuple(x):i for i,x in enumerate(P)}
inv = (0,1,3,2,4)
def point(x):
    y = x%5
    return ids[tuple(y*inv[y[np.flatnonzero(y)[0]]]%5)]
line_of = np.full((m,m),-1,dtype=np.int32)
lines = []
for i in range(m):
    for j in np.flatnonzero(line_of[i,i+1:]<0)+i+1:
        if line_of[i,j]>=0:
            continue
        L = [j]+[point(P[i]+t*P[j]) for t in range(5)]
        line_of[np.ix_(L,L)] = len(lines)
        lines.append(L)
lines = np.array(lines)
perp = (P @ P.T)%5 == 0
hp = np.where(perp)[1].reshape(m,-1)
pl = np.vstack([np.flatnonzero(perp[i]&perp[j]) for i,j in lines[:,:2]])
ii,jj = np.triu_indices(31,1)
pl_lines = np.vstack([np.unique(line_of[a[ii],a[jj]]) for a in pl])
assert pl_lines.shape == (20306,31)

sizes = (1,m,len(lines),len(pl),m,1)
def matrix(d,e,idx):
    return csr_matrix((np.ones(idx.size,dtype=np.int32),idx.ravel(),
                       np.arange(0,idx.size+1,idx.shape[1])),shape=(sizes[d],sizes[e]))
inc = {(2,1):matrix(2,1,lines),(3,1):matrix(3,1,pl),
       (4,1):matrix(4,1,hp),(3,2):matrix(3,2,pl_lines)}
inc[4,2] = inc[3,1].T.tocsr()
inc[4,3] = inc[2,1].T.tocsr()
for d in range(1,6):
    inc[d,0] = csr_matrix(np.ones((sizes[d],1),dtype=np.int32))
for e in range(1,5):
    inc[5,e] = csr_matrix(np.ones((1,sizes[e]),dtype=np.int32))
x,y,z,w,t = P.T
q = (x*y+z*w+t*t)%5
marks = [ids[tuple(a)] for a in [(1,k,0,0,0) for k in range(5)]+[(0,1,0,0,0)]]
weights = np.zeros(m,dtype=np.int64)
weights[marks] = 1 << np.arange(6)
trace = [np.zeros(1,dtype=np.int64),weights]+[inc[d,1]@weights for d in range(2,6)]
valid = [np.ones(1,dtype=bool),np.isin(q,[0,1,4])|(weights!=0)]
for d in range(2,6):
    valid.append(inc[d,d-1]@valid[-1].astype(np.int32)>=2)
print("independent explicit core:",[int(a.sum()) for a in valid],flush=True)

def independent(row,B,N):
    grid = []
    def add(r,tr,below):
        i = len(grid)
        grid.append((r-(2 if tr==63 else int(bool(tr))),tr,{**below,i:1}))
        return i
    bot = add(0,0,{})
    aff = add(1,0,{bot:1})
    dirs = [add(1,1<<i,{bot:1}) for i in range(6)]
    un = add(2,0,{bot:1,aff:B})
    marked = [add(2,1<<i,{bot:1,aff:N if i==row else B,dirs[i]:1}) for i in range(6)]
    inf = add(2,63,{bot:1,**dict.fromkeys(dirs,1)})
    top = add(3,63,{bot:1,aff:B*N,un:N*(N-5),inf:1,**dict.fromkeys(dirs,1),
                    **{j:B if i==row else N for i,j in enumerate(marked)}})
    states = sorted((d+off,d,j) for d in range(6) for j,(off,tr,_) in enumerate(grid)
                    if np.any(valid[d] & (trace[d]==tr)))
    X = np.array([0,1,2],dtype=np.int64)
    F = {}
    @lru_cache(None)
    def lift(d,e,i):
        return inc[d,e]@F[e,i] if d!=e else F[e,i]
    H = np.zeros(3,dtype=np.int64)
    for r,d,j in states:
        off,tr,below = grid[j]
        val = np.zeros((sizes[d],3),dtype=np.int64)
        if r==0:
            val[:] = 1
        for i,k in below.items():
            for e in range(d+1):
                gap = r-e-grid[i][0]
                if gap<=0 or (e,i) not in F or not k:
                    continue
                W = k*(-1)**gap*lift(d,e,i)
                val -= sum(X**l for l in range(gap+1))*W
                if d==5 and j==top:
                    H += X**gap*W[0]
        val[~(valid[d] & (trace[d]==tr))] = 0
        F[d,j] = val
    H += F[5,top][0]
    A,H1,H2 = map(int,H)
    # H(1)-32A=8C+2D; H(2)-243A=54C+12D.
    C,rem = divmod(H2-243*A-6*(H1-32*A),6)
    assert rem==0
    D,rem = divmod(H1-32*A-8*C,2)
    assert rem==0
    lift.cache_clear()
    return A,C,D

for row in (0,1,2):
    ref = G["square/0" if row==0 else "square/1,2"]
    for B,N in [(2,7),(4,8),(5,5)]:
        out = independent(row,B,N)
        assert tuple(g.subs({b:B,n:N}) for g in ref)==out
        print("independent gamma:",row,B,N,out,flush=True)
```
