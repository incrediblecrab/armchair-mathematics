```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

start = monotonic()
H = 13
N = (8192, 4760, 2186, 756, 184, 28)
ab = [(a,d-a) for d in range(6) for a in range(d+1)]

def C(t,j):
    return comb(int(t),int(j)) if 0 <= j <= t else 0

def S(d,k):
    return sum(C(d,j) for j in range(k+1))

T = [[S(t+2*i,i) for i in range(7)] for t in range(149)]
def product(p,q):
    return 2*max(x*y for x,y in zip(T[p],T[q][::-1]))

cases = [(p,q,product(p,q),sum(t*C(p+q,j) for j,t in enumerate(N)))
         for q in range(2,149) for p in range(2,q+1)]
cases = [z for z in cases if z[3] > z[2]]
assert len(cases) == 7622
pv,qv,P,best = np.array(cases,dtype=np.int64).T.copy()

def make_graph():
    words = np.arange(1<<H,dtype=np.int16)
    pre = np.zeros((H+1,len(words)),dtype=np.int8)
    for h in range(1,H+1):
        pre[h] = pre[h-1]+((words>>(h-1))&1)
    peak = np.maximum.reduce([2*pre[h]-h for h in range(H+1)])
    us,gs = [],[]
    for g,(a,b) in enumerate(ab):
        u = words[peak >= np.maximum(2*a,2*pre[-1]+2*b-H)]
        assert len(u) == N[a+b]
        us.extend(u)
        gs.extend([g]*len(u))
    u = np.asarray(us,dtype=np.int16)
    g = np.asarray(gs)
    a,b = np.array(ab,dtype=np.int8)[g].T
    k = pre[-1,u]
    D = np.zeros((len(words),len(words)),dtype=np.int8)
    for h in range(1,H+1):
        for i in range(0,len(words),128):
            sl = slice(i,i+128)
            np.maximum(D[sl],pre[h,sl,None]+pre[h,None,:]-h,out=D[sl])
    lookup,rep,ids = {},[],[]
    for i,ui in enumerate(u):
        bad = D[ui,u] < np.maximum(a[i]+a,k[i]+k+b[i]+b-H)
        assert not bad[i]
        key = np.packbits(bad,bitorder="little").tobytes()
        cl = lookup.get(key)
        if cl is None:
            cl = len(rep)
            rep.append(i)
            lookup[key] = cl
        ids.append(cl)
    del D
    rep = np.array(rep)
    nc = len(rep)
    arr = np.empty((nc,(nc+7)//8),dtype=np.uint8)
    for key,cl in lookup.items():
        row = np.unpackbits(np.frombuffer(key,dtype=np.uint8),bitorder="little")[rep]
        arr[cl] = np.packbits(row,bitorder="little")
    mult = np.zeros((nc,len(ab)),dtype=np.int64)
    np.add.at(mult,(ids,g),1)
    bitcount = np.array([j.bit_count() for j in range(256)],dtype=np.uint8)
    degree = bitcount[arr].sum(axis=1,dtype=np.int64)
    assert (len(u),nc,int(degree.sum())) == (28382,19041,2*31765930)
    return arr,mult,degree

arr,mult,deg = make_graph()
n = len(deg)
print("Rebuilt graph:",n,"classes,",(int(deg.sum())//2),"conflicts, seconds",
      round(monotonic()-start,1),flush=True)

def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def ordering(x,y,seed=0):
    w = mult @ np.array([C(x,a)*C(y,b) for a,b in ab],dtype=np.int64)
    perm = np.lexsort((np.random.default_rng(seed).random(n),
                       deg/np.sqrt(np.maximum(w,1))))
    rows = [bits(np.unpackbits(arr[i],bitorder="little")[perm]) for i in perm]
    return rows,mult[perm]

def cover(rows,weights):
    active = bits(weights>0)
    rem = weights.tolist()
    cost = 0
    while active:
        candidates = active
        clique = []
        while candidates:
            j = (candidates & -candidates).bit_length()-1
            clique.append(j)
            candidates &= rows[j]
        charge = min(rem[j] for j in clique)
        cost += charge
        for j in clique:
            rem[j] -= charge
            if rem[j] == 0:
                active ^= 1<<j
    return cost

def quadrant(x,y,coeff):
    ix = np.flatnonzero((pv>=x)&(qv>=y)&(best>P))
    if not len(ix):
        return
    m = 149
    ca = np.array([[C(t,r) for t in range(m)] for r in range(6)],dtype=np.int64)
    v = np.zeros(len(ix),dtype=np.int64)
    for val,(r,s) in zip(coeff,ab):
        v += val*ca[r,pv[ix]-x]*ca[s,qv[ix]-y]
    # Every certified coefficient is at most its unfiltered total weight.
    # Their Vandermonde sum is therefore at most W(p+q), which fits int64.
    assert np.all(v>=0) and np.all(v<=np.array([cases[k][3] for k in ix]))
    best[ix] = np.minimum(best[ix],v)

anchors = [(2,2),(2,7),(5,5),(5,12),(9,9),(8,23),(14,18),(17,35),
           (27,27),(36,55),(55,55),(2,18),(3,4),(4,7),(2,4),(3,3),
           (2,11),(4,11),(6,8),(8,15),(12,12),(15,25)]
for x,y in anchors:
    if monotonic()-start > 215:
        break
    if not np.any((best>P)&(pv>=x)&(qv>=y)):
        continue
    rows,mm = ordering(x,y)
    coeff = [cover(rows,mm @ np.array([C(x,a-r)*C(y,b-s) for a,b in ab],dtype=np.int64))
             for r,s in ab]
    quadrant(x,y,coeff)
    if x!=y:
        quadrant(y,x,[coeff[ab.index((s,r))] for r,s in ab])
    print("Anchor",(x,y),"constant bound/product",coeff[0],product(x,y),
          "open",int(np.count_nonzero(best>P)),"seconds",round(monotonic()-start,1),flush=True)
    del rows

open_ix = np.flatnonzero(best>P)
print("Remaining by p:",sorted(Counter(map(int,pv[open_ix])).items()))
print("Remaining by q decade:",sorted(Counter(map(int,qv[open_ix]//10*10)).items()))
print("Largest open q:",int(qv[open_ix].max()) if len(open_ix) else None)
print("First 40 unresolved (p,q,upper minus product):",
      [(int(pv[k]),int(qv[k]),int(best[k]-P[k])) for k in open_ix[:40]])
print("Highest-q unresolved:",[(int(pv[k]),int(qv[k]),int(best[k]-P[k]))
                               for k in open_ix[-12:]])
```
