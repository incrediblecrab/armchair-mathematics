```python
import itertools as it
import time
from collections import Counter
import numpy as np

start = time.monotonic()
rng = np.random.default_rng(470703)
# Grötzsch graph: originals 0..4, their Mycielski twins 5..9, apex 10.
blue = np.zeros((11,11), dtype=bool)
for i in range(5):
    for j in ((i-1)%5, (i+1)%5):
        blue[i,j] = blue[i,5+j] = blue[5+j,i] = True
    blue[5+i,10] = blue[10,5+i] = True
red = ~blue
tri = sum(blue[x,y] and blue[x,z] and blue[y,z]
          for x,y,z in it.combinations(range(11),3))
unit = np.array([3]*5+[2]*5+[4])
alpha = max(sum(unit[x] for x in s) for k in range(12)
            for s in it.combinations(range(11),k)
            if all(red[x,y] for x,y in it.combinations(s,2)))
print("blue triangles, base order, base red clique, t=1 weights:",
      tri, unit.sum(), alpha, (5*unit).tolist(), flush=True)
assert tri == 0 and unit.sum() == 29

def evaluate(w, energy=False):
    L = np.ones(w.shape, dtype=np.uint8)
    R = L.copy()
    d,r = L[:,-1].copy(), R[:,0].copy()
    if energy:
        power = 2.0**np.arange(w.shape[1]+1)
        cost = np.full(len(w), 4.)
    for g in range(1,w.shape[1]):
        e = red[w[:,:-g],w[:,g:]]
        x,y = L[:,:-1],R[:,1:]
        L,R = np.maximum(x,e*(1+y)),np.maximum(y,e*(1+x))
        np.maximum(d,L[:,-1],out=d)
        np.maximum(r,R[:,0],out=r)
        if energy:
            cost += power[L[:,-1]] + power[R[:,0]]
    return d,r,np.log2(cost) if energy else None

def expand(labs, mass):
    return np.repeat(labs.ravel(),mass.ravel()).reshape(len(labs),-1)

# D5 normalizes the relative order of originals: 0 first and 1 before 4.
orig = np.array([(0,)+s for s in it.permutations(range(1,5))
                 if s.index(1)<s.index(4)], dtype=np.uint8)
other = np.array(list(it.permutations(range(5,11))), dtype=np.uint8)
orig,other = np.repeat(orig,len(other),axis=0),np.tile(other,(len(orig),1))
z = np.empty((len(orig),11),dtype=np.uint8)
hist = Counter()
best = 30
for ix in it.combinations(range(11),5):
    z[:,ix] = orig
    z[:,[i for i in range(11) if i not in ix]] = other
    d,r,_ = evaluate(expand(z,unit[z]))
    m = np.maximum(d,r)
    hist.update({i:int(c) for i,c in enumerate(np.bincount(m)) if c})
    j = int(m.argmin())
    if m[j] < best:
        best,seed = int(m[j]),z[j].copy()
assert sum(hist.values()) == 3991680
print("one-run exhaustive at base weights: representatives =", sum(hist.values()),
      "histogram =", sorted(hist.items()), "minimizer =", seed.tolist(), flush=True)

# Uniform inflation by s preserves a path of k vertices as one of sk:
# dividing the expanded selected ranks by s sends each required edge
# to an original path edge or to a pair inside the same (red) block.
seedword = np.repeat(seed,5*unit[seed])
d,r,_ = evaluate(seedword[None,:])
print("one-run universal lower bound for N=145t:",5*best,"times t;",
      "actual direct/reflected for inflated seed at t=1:",int(d[0]),int(r[0]),flush=True)

# Search the full two-run model, including zero and unequal parts.
B = 256
row = np.arange(B)[:,None]
pos = np.arange(22)[None,:]
def search(scale, warm, deadline):
    tot = scale*unit
    def score(order,cuts):
        labels = order%11
        mass = np.concatenate((cuts,tot-cuts),axis=1)[row,order]
        w = expand(labels,mass)
        d,r,E = evaluate(w,True)
        return d,r,E
    record = (1000,float("inf"))
    cnt = 0
    epoch = 0
    while epoch == 0 or time.monotonic() < deadline:
        order = np.argsort(rng.random((B,22)),axis=1)
        cuts = rng.integers(0,tot+1,(B,11))
        order[:B//3] = np.r_[seed,seed+11]
        cuts[:B//3] = tot
        if warm is not None:
            order[B//3:2*B//3] = warm[0]
            cuts[B//3:2*B//3] = warm[1]
        if epoch:
            order[-B//6:] = bo
            cuts[-B//6:] = bc
        d,r,E = score(order,cuts)
        cnt += B
        for step in range(193):
            if step:
                u,v = rng.integers(0,22,(2,B,1))
                lo,hi = np.minimum(u,v),np.maximum(u,v)
                kind = rng.integers(0,6,(B,1))
                rev = np.where((lo<=pos)&(pos<=hi),lo+hi-pos,pos)
                ins = np.where(pos==v,u,np.where((u<=pos)&(pos<v),pos+1,
                               np.where((v<pos)&(pos<=u),pos-1,pos)))
                swp = np.where(pos==u,v,np.where(pos==v,u,pos))
                no = order[row,np.where(kind==0,rev,np.where(kind==1,ins,
                               np.where(kind==2,swp,pos)))]
                nc = cuts.copy()
                h = rng.integers(0,11,B)
                t = np.flatnonzero(kind[:,0]>=3)
                nc[t,h[t]] = rng.integers(0,tot[h[t]]+1)
                nd,nr,NE = score(no,nc)
                cnt += B
                temp = scale*0.68*(0.035/0.68)**(step/192)
                take = NE-E <= -temp*np.log(np.maximum(1e-300,rng.random(B)))
                order[take],cuts[take] = no[take],nc[take]
                d[take],r[take],E[take] = nd[take],nr[take],NE[take]
            m = np.maximum(d,r)
            j = int(np.lexsort((E,m))[0])
            key = (int(m[j]),float(E[j]))
            if key < record:
                record = key
                bo,bc = order[j].copy(),cuts[j].copy()
                br = int(d[j]),int(r[j])
            if (scale==5 and record[0]<59) or time.monotonic()>=deadline:
                break
        epoch += 1
        if scale==5 and record[0]<59:
            break
    labels = bo%11
    mass = np.r_[bc,tot-bc][bo]
    w = np.repeat(labels,mass)
    print("scale =",scale,"evaluations including repeats =",cnt,"best direct/reflected =",br,
          "occupied (label,weight) =",[(int(i),int(v)) for i,v in zip(labels,mass) if v],
          flush=True)
    return bo,bc,w

mid = min(start+185,time.monotonic()+62)
bo,bc,_ = search(1,None,mid)
_,_,w = search(5,(bo,5*bc),start+266)

# Independent exact embedding counts at a=59: the outer endpoint is
# either skipped or used, in which case the remaining orientation flips.
def counts(w,a):
    n = len(w)
    L = [[int(i<=j) for j in range(n)] for i in range(n)]
    R = [s[:] for s in L]
    edges = red[w[:,None],w]
    for k in range(2,a+1):
        D,F = [[0]*n for _ in w],[[0]*n for _ in w]
        for g in range(k-1,n):
            for i in range(n-g):
                j = i+g
                D[i][j],F[i][j] = D[i][j-1],F[i+1][j]
                if edges[i,j]:
                    D[i][j] += R[i+1][j]
                    F[i][j] += L[i][j-1]
        L,R = D,F
    return sum(s[-1] for s in L),sum(R[0])

c = counts(w,59)
print("N=145, a=59, b=3, exact direct/reflected counts =",c,
      "blue triangles =",int(tri), "counterexample =",c==(0,0),flush=True)
```
