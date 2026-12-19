```python
from collections import Counter
import itertools
import numpy as np
import sympy as sp

n = 7
pts = [(i,j) for i in range(n+1) for j in range(n-i+1)]
ip = [p for p in pts if min(*p,n-sum(p))>0]
ix = {p:k for k,p in enumerate(pts)}
ii = [ix[p] for p in ip]
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def plus(p,d): return (p[0]+d[0],p[1]+d[1])
rows = {}
for p in pts:
    for k in range(3):
        q,u,v = [plus(p,dirs[l%6]) for l in (k,k-1,k+1)]
        if all(z in ix for z in (q,u,v)):
            e = tuple(sorted((p,q)))
            rows[e] = (p,q,u,v)
rh = [rows[e] for e in sorted(rows)]
F = np.array([[int(z==p)+int(z==q)-int(z==u)-int(z==v) for z in pts]
              for p,q,u,v in rh],dtype=int)
H = np.array([0,32,60,80,96,108,120,128,20,51,73,93,108,120,128,
              36,64,86,104,116,124,48,76,94,110,120,60,84,100,112,
              68,84,100,68,84,68])
S = F@H
J = [4,8,11,13,16,24,27,30,34,42,45,51,54,56,58]
det = sp.Matrix(F[J][:,ii].tolist()).det()
assert S.min()>=0 and np.all(S[J]==0) and det==-8
assert all(H[ix[p]]%4==0 for p in pts if p not in ip) and any(H%2)
paths = [[(i,0) for i in range(8)],[(7-i,i) for i in range(8)],[(0,i) for i in range(8)]]
lam,mu,nu = [tuple(int(H[ix[q]]-H[ix[p]])//4 for p,q in zip(path,path[1:]))
             for path in paths]
assert all(sum(p)==sum(sorted(p,reverse=True)) and min(p)>=0 and
           p==tuple(sorted(p,reverse=True)) for p in (lam,mu,nu))

# Enumerate integral hives. Consecutive j-slopes interlace between i-rows;
# these necessary rhombi give finite inclusive bounds on every new height.
rhby = [[t for t in rh if max(p[0] for p in t)==i] for i in range(8)]
h = {p:int(H[ix[p]])//4 for p in pts if p not in ip}
hives = []
def row(i):
    if i==8:
        G = np.array([h[p] for p in pts])
        assert (F@G).min()>=0
        hives.append(tuple(G[ii].tolist()))
        return
    def fill(j):
        if j>n-i:
            if all(h[p]+h[q]>=h[u]+h[v] for p,q,u,v in rhby[i]):
                row(i+1)
            return
        prev = h[i,j-1]
        low = prev+h[i-1,j+1]-h[i-1,j]
        high = prev+h[i-1,j]-h[i-1,j-1]
        if j==n-i:
            if low<=h[i,j]<=high: fill(j+1)
        else:
            for a in range(low,high+1):
                h[i,j]=a
                fill(j+1)
            h.pop((i,j),None)
    fill(1)
row(1)
assert len(hives)==len(set(hives))

# Independent LR-rule count: fill skew rows from right to left, top to bottom,
# enforcing the content, both semistandard conditions and every lattice prefix.
cells = [(i,j) for i in range(7) for j in range(nu[i],lam[i],-1)]
T = {}
used = [0]*7
def tableaux(k):
    if k==len(cells):
        assert tuple(used)==mu
        return 1
    i,j = cells[k]
    lower = T.get((i-1,j),0)+1
    upper = T.get((i,j+1),7)
    ans = 0
    for v in range(lower,upper+1):
        d=v-1
        if used[d]==mu[d] or (d and used[d]==used[d-1]): continue
        T[i,j]=v
        used[d]+=1
        ans+=tableaux(k+1)
        used[d]-=1
        del T[i,j]
    return ans
ct=tableaux(0)
assert ct==len(hives) and ct>=4
B=H[ii]//4
binary=[]
for g in hives:
    x=np.array(g)-B
    if np.all((x==0)|(x==1)):
        binary.append(sum(1<<j for j in range(15) if x[j]))
assert len(binary)==10
print("partitions (lambda,mu,nu):",lam,mu,nu)
print("zero-slack rows:",np.flatnonzero(S==0).tolist(),"selected determinant:",det)
print("exact base hives:",len(hives),"exact LR tableaux:",ct)
print("all binary correction masks:",sorted(binary))
print("interior floor(H/4):",B.tolist())
print("four integral hives (interiors; boundary is that of H/4):")
for z in sorted(binary)[:4]:
    print((B+np.array([(z>>j)&1 for j in range(15)])).tolist())
```
