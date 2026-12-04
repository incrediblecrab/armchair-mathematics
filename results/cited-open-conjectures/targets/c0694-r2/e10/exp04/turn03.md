```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
import numpy as np
from scipy.optimize import linear_sum_assignment

# Complete whole double cosets, not just individual rows. Start again from
# the prescribed 300 pins. Couple the full H-orbit of w=(0,1,z).
I = np.arange(25, dtype=np.uint8)
A = np.array([[(x%5+y%5)%5 + 5*((x//5+y//5)%5) for y in I.tolist()]
              for x in I.tolist()], dtype=np.uint8)
M = np.array([[(x%5*(y%5)+2*(x//5)*(y//5))%5
               + 5*((x%5*(y//5)+(x//5)*(y%5))%5) for y in I.tolist()]
              for x in I.tolist()], dtype=np.uint8)
u,v = np.array(list(combinations(range(25),2))).T
T = np.tile(I,(300,1))
T[np.arange(300),u],T[np.arange(300),v] = v,u
neg = np.argmax(A==0,axis=1)
recip = np.argmax(M==1,axis=1)
d,m = A[v,neg[u]],M[3,A[u,v]]
a = recip[M[d,d]]
H = M[a[:,None],A[I,m[:,None]]]
HI = np.argsort(H,axis=1).astype(np.uint8)
Y = M[5]
assert len(set(map(bytes,H)))==300
assert np.min(np.count_nonzero(H[np.any(H!=I,axis=1)]!=I,axis=1))==24
assert np.all(np.sum(H[:,u]>H[:,v],axis=1)%2==0) and np.sum(Y[u]>Y[v])%2==1

def conj(p):
    return np.take_along_axis(H,p[HI],axis=1)

edge = np.zeros((25,25),dtype=np.int16)
edge[u,v] = edge[v,u] = np.arange(300)
act = edge[H[:,u],H[:,v]]  # act[g,k] = k^g
C = [0,next(iter(sorted(set(range(300))-set(act[:,0]))))]
orb = np.array([int(k not in act[:,0]) for k in range(300)])
toC = np.array([np.flatnonzero(act[:,k]==C[orb[k]]) for k in range(300)])
assert toC.shape==(300,2)

w = I.copy()
w[[0,1,5]] = [1,5,0]
W = conj(w)
assert len(set(map(bytes,W)))==300
P = w[T]
seed = {bytes(t):k for k,t in enumerate(T)}
pins = {seed[bytes(p)] for p in P if bytes(p) in seed}

# Give each sparse representative p an edge f(p), with f(p^g)=f(p)^g.
# Its actual center is p H[f(p)] Y. Within an orbit of p, the opposite
# representatives p^H[f(p)] are checked explicitly for bijectivity below.
lookup = {}
records = []
for p in P:
    b = bytes(p)
    if b in seed:
        continue
    if b not in lookup:
        i = len(records)
        img = conj(p)
        records.append([p, img, []])
        for g,q in enumerate(img):
            lookup[bytes(q)] = (i,g)
    i,g = lookup[b]
    records[i][2].append(g)

# A choice for a double coset has at most two representatives per canonical
# edge. Checking the two canonical fibers suffices for ALL equal-phase pairs.
fib,slots,base = [],[],[]
for p,img,gs in records:
    q = img[toC]
    f = act[np.array(gs)].T.copy()
    ok = np.all(act[np.all(img==p,axis=1)]==np.arange(300),axis=0)
    if f.shape[1]>1:
        ok &= np.all(np.diff(np.sort(f,axis=1),axis=1)!=0,axis=1)
    ok &= ~np.isin(f,list(pins)).any(axis=1)
    delta = np.count_nonzero(q[:,0]!=q[:,1],axis=1)
    ok &= (delta==0)|(delta>4)
    ok &= np.all(np.count_nonzero(q!=T[np.array(C)[orb],None,:],axis=2)>4,axis=1)
    fib.append(q)
    slots.append(f)
    base.append(ok)
print("seed slots in w, double cosets by (row multiplicity, orbit size):",
      len(pins), sorted(Counter((len(r[2]),len(set(map(bytes,r[1]))))
                                for r in records).items()),flush=True)
print("initial admissible phase counts:",sorted(Counter(int(o.sum()) for o in base).items()),
      flush=True)
assert all(o.any() for o in base)

rng = np.random.Generator(np.random.PCG64(250302))
hard = sorted([i for i,f in enumerate(slots) if f.shape[1]>1 or base[i].sum()<80],
              key=lambda i:(int(base[i].sum()),-slots[i].shape[1],i))
easy = [i for i in range(len(records)) if i not in hard]
bad = 1<<43
best = len(records)
def search():
    global best
    for attempt in range(12):
        chosen = {}
        used = set(pins)
        fixed = [[],[]]
        for i in hard:
            for k in rng.permutation(np.flatnonzero(base[i])):
                if used.intersection(slots[i][k]):
                    continue
                qs = fib[i][k]
                prev = fixed[orb[k]]
                if prev and np.any(np.count_nonzero(qs[:,None,:]!=np.array(prev),axis=2)<=4):
                    continue
                chosen[i] = int(k)
                used.update(slots[i][k])
                prev.extend(qs)
                break
            else:
                break
        if len(chosen)!=len(hard):
            continue
        free = np.array(sorted(set(range(300))-used))
        assert len(free)==len(easy)
        cost = rng.integers(0,1<<24,(len(free),len(free)),dtype=np.int64)
        for j,i in enumerate(easy):
            assert np.all(slots[i][base[i],0]==np.arange(300)[base[i]])
            ok = base[i][free].copy()
            for s in (0,1):
                jj = np.flatnonzero(ok & (orb[free]==s))
                for p in fixed[s]:
                    ok[jj] &= np.all(np.count_nonzero(fib[i][free[jj]]!=p,axis=2)>4,axis=1)
            cost[j,~ok] = bad
        for it in range(250):
            rr,cc = linear_sum_assignment(cost)
            if np.any(cost[rr,cc]==bad):
                break
            ks = free[cc]
            kill = set()
            for s in (0,1):
                js = np.flatnonzero(orb[ks]==s)
                qs = np.array([fib[easy[j]][ks[j]] for j in js]).reshape(-1,25)
                j1,j2 = np.triu_indices(len(qs),1)
                hit = (j1//2!=j2//2) & (np.count_nonzero(qs[j1]!=qs[j2],axis=1)<=4)
                for x,y in set(zip(js[j1[hit]//2].tolist(),js[j2[hit]//2].tolist())):
                    if x not in kill and y not in kill:
                        kill.add((x,y)[int(rng.integers(2))])
            if not kill:
                chosen.update((i,int(k)) for i,k in zip(easy,ks))
                return chosen,attempt,it
            best = min(best,len(kill))
            for j in kill:
                cost[j,cc[j]] = bad
    return None

result = search()
if result is None:
    print("Matching heuristic exhausted; smallest outstanding collision cut:",best,
          "(not an infeasibility certificate)")
else:
    chosen,attempt,it = result
    D = seed.copy()
    for i,(_,img,_) in enumerate(records):
        k = chosen[i]
        for g,p in enumerate(img):
            col = int(act[g,k])
            old = D.setdefault(bytes(p),col)
            assert old==col
    right = set()
    groups = [[] for _ in range(300)]
    for p,k in D.items():
        q = np.frombuffer(p,dtype=np.uint8)
        right.add(bytes(H[k][q[HI[k]]]))
        groups[k].append(p)
    assert right==set(D)
    rows = {bytes(I)}|set(map(bytes,W))
    needed = {bytes(p) for b in rows for p in np.frombuffer(b,dtype=np.uint8)[T]}
    assert needed==set(D)

    # Enumerate actual sparse T-products per phase independently of search.
    # A collision across different phases would express a nonidentity
    # affine as a product of two permutations of support at most maxsupp.
    total = maxsupp = 0
    for k,raw in enumerate(groups):
        ps = np.frombuffer(b''.join(raw),dtype=np.uint8).reshape(-1,25)
        prod = ps[:,T].reshape(-1,25)
        maxsupp = max(maxsupp,int(np.count_nonzero(prod!=I,axis=1).max()))
        ss = set(map(bytes,prod))
        assert len(ss)==len(raw)*300 and rows<=ss
        total += len(ss)
    assert 2*maxsupp<24
    print("full double cosets (including two seed orbits), centers, distinct products:",
          len(records)+2,len(D),total)
    print("both orientations: complete rows on the H-closed set, max sparse product support:",
          len(rows),maxsupp)
    print("fiber-size histogram:",sorted(Counter(map(len,groups)).items()))
    print("matching attempt / iteration:",attempt,it)
    print("representatives in first-appearance order for rebuilding: phase indices",
          [chosen[i] for i in range(len(records))])
    print("phase SHA256:",sha256(b''.join(p+D[p].to_bytes(2,'little')
                                         for p in sorted(D))).hexdigest())
```
