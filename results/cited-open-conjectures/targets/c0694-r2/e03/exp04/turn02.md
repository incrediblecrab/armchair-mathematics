```python
from itertools import combinations
from collections import Counter
import numpy as np

F = np.arange(25)
x, y = F[:, None], F[None, :]
A = (x%5 + y%5)%5 + 5*((x//5 + y//5)%5)
U = (x%5*(y%5) + 2*(x//5)*(y//5))%5 + 5*((x%5*(y//5) + x//5*(y%5))%5)
P = [np.ones(25, dtype=int)]
for _ in range(24):
    P.append(U[P[-1], F])
assert len({p[7] for p in P[1:]}) == 24  # u = 2+z

# Over Q we can average over ALL simultaneous parity-preserving scalings.
# The zero triple is fixed, so its averaged bit must still be a bit.
v = np.arange(25**3)
i,j,k = v%25, v//25%25, v//625
def enc(a,b,c):
    return a+25*b+625*c
gens = []
for b in (1,5):
    gens.append(enc(i,A[j,U[U[2,b],i]],A[k,A[U[U[3,b],j],U[U[3,U[b,b]],i]]]))
for a,c in ((7,7),(1,U[7,7])):
    gens.append(enc(*(U[U[c,P[e][a]],m] for e,m in enumerate((i,j,k),1))))
gens.append(enc(P[5][i],P[5][j],P[5][k]))
orb = np.full(len(v),-1,dtype=int)
reps = []
for s in v:
    if orb[s]>=0:
        continue
    h=len(reps)
    reps.append(int(s))
    orb[s]=h
    todo=[s]
    while todo:
        t=todo.pop()
        for f in gens:
            w=f[t]
            if orb[w]<0:
                orb[w]=h
                todo.append(w)
n=len(reps)
print("orbit representatives:", reps)
print("orbit sizes:", np.bincount(orb).tolist())

a,b=np.triu_indices(25,1)
sw=np.tile(F,(300,1))
sw[np.arange(300),a],sw[np.arange(300),b]=b,a
def row(g):
    assert g[0]==0 and len(set(g))==25 and np.sum(g[a]>g[b])%2==1
    terms=U[np.array(P[1:4])[:,None,:],g[sw][None,:,:]]
    ids=enc(*((terms%5).sum(axis=2)%5 + 5*((terms//5).sum(axis=2)%5)))
    assert len(set(ids))==300
    return np.bincount(orb[ids],minlength=n)

def cases():
    yield "zx", U[5,F]
    for cycle in [(1,2)] + [(1,2,3,q) for q in range(4,25)]:
        g=F.copy()
        g[list(cycle)]=list(cycle[1:]+cycle[:1])
        yield str(cycle),g
    for p,q in combinations(range(2,25),2):
        g=U[5,F].copy()
        g[[1,p,q]]=g[[p,q,1]]
        yield f"(1 {p} {q}) then zx",g
    for p,q in combinations(range(3,25),2):
        g=F.copy()
        g[[1,2,p,q]]=[2,p,q,1]
        yield f"(1 2 {p} {q})",g

basis={}
kept=[]
for name,g in cases():
    r=row(g)
    w=r%7
    while np.any(w):
        p=int(np.flatnonzero(w)[0])
        if p not in basis:
            basis[p]=(w*pow(int(w[p]),-1,7))%7
            kept.append((name,r))
            break
        w=(w-w[p]*basis[p])%7
    if len(kept)==n:
        break
print("rank modulo 7:",len(kept),"of",n)
for name,r in kept:
    print(name,r.tolist())
if len(kept)==n:
    import sympy as sp
    B=sp.Matrix(np.array([r for _,r in kept]).tolist())
    print("det(B) mod 7:",int(B.det(method="domain-ge"))%7)
    weights=B.T.inv()*sp.eye(n)[:,0]
    scale=sp.ilcm(*(a.q for a in weights))
    print("integer row multipliers isolating column zero:",list(weights*scale))
    print("zero-column coefficient:",scale,"right side:",sum(weights)*scale)
    print("forced X(0,0,0):",sum(weights))
```
