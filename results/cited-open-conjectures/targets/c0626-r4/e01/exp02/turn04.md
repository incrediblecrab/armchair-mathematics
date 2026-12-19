```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Count indexed witnesses at the first admissible size, not just support.
H = range(9)
U = (1,2,3,6)
choices = [[] for _ in H]
for m in product(range(3), repeat=4):
    x = -sum(a*(u%3) for a,u in zip(m,U)) % 3
    y = -sum(a*(u//3) for a,u in zip(m,U)) % 3
    choices[x+3*y].append(m)
M = np.array(choices,dtype=np.int16)
L = M.sum(axis=2)
W = 2**(M==1).sum(axis=2)
twists = np.array(list(product(H,repeat=4)),dtype=np.int16)
plus = [(s%3+1)%3+3*(s//3) for s in H]
best = None
ties = 0
for off in range(0,len(twists),96):
    v = twists[off:off+96]
    out = (np.einsum('ijc,bc->bij',M,v%3)%3 +
           3*(np.einsum('ijc,bc->bij',M,v//3)%3))
    b = np.arange(len(v))
    D = np.zeros((len(v),9,9,22),dtype=np.int64)
    D[:,H,H,0] = 1
    for _ in range(5):
        E = np.zeros_like(D)
        for s in H:
            for j in range(9):
                l = int(L[s,j])
                E[:,s,:,l:] += int(W[s,j])*D[b,out[:,s,j],:,:22-l]
        D = E
    un = D[:,H,H,21].sum(axis=1)
    ma = D[:,plus,H,20].sum(axis=1)
    for i,(u,m) in enumerate(zip(un,ma)):
        rec = (int(u+m),tuple(map(int,v[i])),int(u),int(m))
        if best is None or rec[0]<best[0]:
            best,ties = rec,1
        elif rec[0]==best[0]:
            ties += 1
        if not off and not i:
            assert (u,m)==(0,2325976)
print("h=5 minimum (N21,twist,without,with), number of minimizers:",best,ties,flush=True)

T = list(product(range(3),repeat=2))
best = None
ties = 0
for rem in combinations_with_replacement(T,3):
    w = ((1,0),)+rem
    edges = [[] for _ in range(3)]
    for m in product(range(2),repeat=4):
        s = -sum(a*x for a,(x,y) in zip(m,w))%3
        t = sum(a*y for a,(x,y) in zip(m,w))%3
        edges[s].append((t,sum(m)))
    D = np.zeros((3,3,16),dtype=np.int64)
    D[range(3),range(3),0] = 1
    for j in range(7):
        if j==6:
            D6 = D
        E = np.zeros_like(D)
        for s in range(3):
            for t,l in edges[s]:
                E[s,:,l:] += D[t,:,:16-l]
        D = E
    un = int(D[range(3),range(3),15].sum())
    for c,d in T:
        ma = sum(int(D6[(t+d)%3,s,14-l]) for s in range(3) for t,l in edges[(s+c)%3])
        rec = (un+ma,w,(c,d),un,ma)
        if best is None or rec[0]<best[0]:
            best,ties = rec,1
        elif rec[0]==best[0]:
            ties += 1
print("r=7 minimum (N15,templates,mark,without,with), number of minimizers:",best,ties,flush=True)

# Degree-independent rational witnesses. Select a whole f orbit with
# value at 1 opposite that of the initial whole g orbit. In the latter
# exchange the indicated indexed terms. Check actual coordinate sums.
def trim(p):
    p = tuple(p)
    while p and not p[-1]:
        p = p[:-1]
    return p
def coprime(p,q):
    while q:
        while p and len(p)>=len(q):
            a = p[-1]*q[-1]%3
            k = len(p)-len(q)
            p = trim(p[:k]+tuple((v-a*w)%3 for v,w in zip(p[k:],q)))
        p,q = q,p
    return len(p)==1
polys = {trim(p) for p in product(range(3),repeat=5) if p[0] and sum(p)%3}
for r in (7,16,25):
    mod = (2,)+(0,)*(r-1)+(1,)
    valid = [p for p in polys if coprime(mod,p)]
    forder,gparts = {},{}
    for p in valid:
        A = np.array([np.roll(np.pad(p,(0,r-len(p))),i) for i in range(r)])
        B = A+np.roll(A,-1,axis=0)
        forder[p] = (A.sum(axis=0),B.sum(axis=0))
        un = B[1:].sum(axis=0)+A[0]+A[1]
        keep = [i for i in range(r) if i not in (r-1,2,3)]
        ma = A[keep].sum(axis=0)+B[[r-1,0,2]].sum(axis=0)+A[0]-A[1]
        assert len(keep)+3+1+r==2*r+1 and (r-1)+2+r==2*r+1
        gparts[p] = (un,ma)
    total = 0
    for f,g in product(valid,repeat=2):
        if g[0]!=1 or not coprime(f,g):
            continue
        for alpha,gsum in zip((2,1),gparts[g]):
            beta = -alpha*sum(g)*sum(f)%3  # inverse of f(1) equals f(1)
            assert beta in (1,2) and not np.any((gsum+forder[f][beta-1])%3)
        total += 1
    print("rational r, unit coprime pairs, explicit witnesses per pair:",r,total,2)
```
