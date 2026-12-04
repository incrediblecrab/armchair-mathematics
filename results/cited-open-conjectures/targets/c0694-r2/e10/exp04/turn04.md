```python
from collections import Counter
from itertools import combinations
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

I = np.arange(25, dtype=np.uint8)
A = np.array([[(x%5+y%5)%5+5*((x//5+y//5)%5) for y in range(25)]
              for x in range(25)],dtype=np.uint8)
M = np.array([[(x%5*(y%5)+2*(x//5)*(y//5))%5+
               5*((x%5*(y//5)+(x//5)*(y%5))%5) for y in range(25)]
              for x in range(25)],dtype=np.uint8)
u,v = np.array(list(combinations(range(25),2))).T
T = np.tile(I,(300,1))
T[np.arange(300),u],T[np.arange(300),v] = v,u
neg = np.argmax(A==0,axis=1)
recip = np.argmax(M==1,axis=1)
d,m = A[v,neg[u]],M[3,A[u,v]]
a = recip[M[d,d]]
H = M[a[:,None],A[I,m[:,None]]]
HI = np.argsort(H,axis=1).astype(np.uint8)
edge = np.zeros((25,25),dtype=np.int16)
edge[u,v] = edge[v,u] = np.arange(300)
act = edge[H[:,u],H[:,v]]
fix = act==np.arange(300)
e = int(np.flatnonzero(np.all(H==I,axis=1))[0])
assert len(set(map(bytes,H)))==300 and np.sum(fix)==600
groups = [np.arange(300),np.flatnonzero((a==1)|(a==4)),np.array([e])]
names = ["H-equivariant","translation/reflection-equivariant","no equivariance"]
seed = {bytes(t):k for k,t in enumerate(T)}

# All normalized nonidentity rows at distance two: no sampling.
todo = {bytes(w) for t in T for w in t[T] if np.any(w!=I)}
assert len(todo)==42550
W = []
while todo:
    w = np.frombuffer(min(todo),dtype=np.uint8)
    orbit = set(map(bytes,np.take_along_axis(H,w[HI],axis=1)))
    W.append((w,len(orbit)))
    todo.difference_update(orbit)
print("rows by (support, H-orbit size):",
      sorted(Counter((int(np.sum(w!=I)),n) for w,n in W).items()),flush=True)

def order(h):
    p = h.copy()
    i = 1
    while np.any(p!=I):
        p = h[p]
        i += 1
    return i

def cycles(p):
    rem = set(np.flatnonzero(p!=I).tolist())
    out = []
    while rem:
        x = min(rem)
        c = []
        while x in rem:
            c.append(x)
            rem.remove(x)
            x = int(p[x])
        out.append(tuple(c))
    return out

# If f(p^g)=f(p)^g, a fixed p needs a fixed edge. Inside the row,
# J=C_K(w) acts on its 300 slots. A J-equivariant bijection is a
# matching of J-orbits of the same size, with a stabilizer-compatible
# choice at the representative. This is necessary, not sufficient for
# compatibility between distinct rows.
def equivariant_matching(ok,J):
    covered = np.zeros(300,dtype=bool)
    orbs = []
    for t in range(300):
        if not covered[t]:
            o = np.unique(act[J,t])
            covered[o] = True
            orbs.append(o)
    ix = np.empty(300,dtype=int)
    for j,o in enumerate(orbs):
        ix[o] = j
    sz = np.array([len(o) for o in orbs])
    graph = np.zeros((len(orbs),len(orbs)),bool)
    for i,o in enumerate(orbs):
        t = o[0]
        keep = ok[t] & (sz[ix]==len(o))
        if keep.any():
            keep &= np.all(fix[J[fix[J,t]]],axis=0)
            graph[i,ix[keep]] = True
    match = maximum_bipartite_matching(csr_matrix(graph),perm_type='column')
    return np.all(match>=0)

hist = [Counter() for _ in groups]
causes = Counter()
ex = {}
reflection = [int(np.flatnonzero((a==4)&(H[:,c]==c))[0]) for c in range(25)]
for w,n in W:
    P = w[T]
    Cw = np.all(H[:,w]==w[H],axis=1)
    Cp = np.array([np.all(H[:,p]==p[H],axis=1) for p in P])
    base = np.count_nonzero(P[:,None,:]!=T[None,:,:],axis=2)>4
    for i,p in enumerate(P):
        if bytes(p) in seed:
            base[i,:] = False
            base[i,seed[bytes(p)]] = True
    # In H and the order-50 subgroup, each edge stabilizer is
    # {1,reflection about its midpoint}. Equal-color conjugate centers
    # must either coincide or have Hamming distance >4.
    selfok = np.ones_like(base)
    for c,g in enumerate(reflection):
        dist = np.count_nonzero(P!=H[g][P[:,HI[g]]],axis=1)
        selfok[:,m==c] = ((dist==0)|(dist>4))[:,None]
    for s,K in enumerate(groups):
        ok = base.copy()
        badstab = np.zeros(300,dtype=bool)
        for i in np.flatnonzero(np.sum(Cp[:,K],axis=1)>1):
            gs = K[Cp[i,K]]
            possible = np.all(fix[gs],axis=0)
            if not np.any(possible):
                badstab[i] = True
                if s==0:
                    typ = tuple(sorted(map(len,cycles(P[i]))))
                    signature = tuple(sorted(order(H[g]) for g in gs))
                    key = (len(np.flatnonzero(w!=I)),typ,signature)
                    causes[key] += n
                    if key not in ex:
                        ex[key] = (cycles(w),(int(u[i]),int(v[i])),cycles(P[i]),
                                   [(int(a[g]),int(H[g,0])) for g in gs])
            ok[i] &= possible
        if s!=2:
            ok &= selfok
        status = ("no stabilizer-fixed edge" if badstab.any() else
                  "empty domain after packing" if not ok.all(axis=1).any() and not ok.any(axis=1).all() else
                  "orbit matching" if equivariant_matching(ok,K[Cw[K]]) else "Hall deficit")
        hist[s][int(np.sum(w!=I)),status] += n
for name,h in zip(names,hist):
    print(name,sorted(h.items()))
print("H fixed-edge obstruction incidences by (row support, center cycles, stabilizer orders):",
      sorted(causes.items()))
for key,example in sorted(ex.items()):
    print("w cycles, prefix swap, p=t w cycles, stabilizer (slope, intercept):",key,example)
```
