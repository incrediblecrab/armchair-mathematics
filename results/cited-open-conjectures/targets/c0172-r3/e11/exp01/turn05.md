```python
from collections import deque
from functools import lru_cache
from itertools import permutations
import numpy as np

# Independent audit: rows are Python integers; multiplication is union
# of rows of the right operand, never arithmetic matrix multiplication.
def plus(m, c):
    z = m | (1 << c)
    return 15 if z.bit_count() >= 3 else z

def supplies(c):
    return sorted({15} | {plus(1 << c, d) for d in range(4)})

V = [(x,r,s,t) for x in range(4) for r in range(4)
     for s in supplies(r) for t in supplies(x)]
I = {v:i for i,v in enumerate(V)}
n = len(V)

@lru_cache(maxsize=20000)
def members(m):
    a = []
    while m:
        b = m & -m
        a.append(b.bit_length()-1)
        m ^= b
    return tuple(a)

def image(m, rows):
    z = 0
    for j in members(m):
        z |= rows[j]
    return z

def act(p):
    pm = [sum(1 << p[c] for c in range(4) if m >> c & 1) for m in range(16)]
    return [I[p[x],p[r],pm[s],pm[t]] for x,r,s,t in V]

acts = [act(p) for p in permutations(range(4))]
unit = [[1 << j for j in a] for a in acts]
reps, orb = [], [None]*n
for i in range(n):
    if orb[i] is not None:
        continue
    for g,a in enumerate(acts):
        if orb[a[i]] is None:
            orb[a[i]] = (len(reps),g)
    reps.append(i)

@lru_cache(maxsize=65536)
def rename(m,g):
    return image(m,unit[g])

def full(a):
    return tuple(rename(a[j],g) for j,g in orb)

def proj(f):
    return tuple(f[i] for i in reps)

def sub(a,b):
    return all(not (x & ~y) for x,y in zip(a,b,strict=True))

def product(a,b):
    return tuple(image(m,b) for m in a)

W = tuple(sum(1 << j for j,(y,q,u,v) in enumerate(V)
              if (x,r)==(y,q) and (u & s)==u and (v & t)==v)
          for x,r,s,t in V)
C, R = [], []
for x,r,s,t in V:
    C.append(sum(1 << I[z,r,plus(1 << x,r),plus(t,z)]
                 for z in range(4) if plus(s,z)==15))
    R.append(sum(1 << I[x,z,plus(s,z),plus(1 << x,r)]
                 for z in range(4) if plus(t,z)==15))

def antichain_add(pool,a,w):
    if any(sub(b,a) for b in pool):
        return False
    for b in list(pool):
        if sub(a,b):
            del pool[b]
    pool[a] = w
    return True

def paths(E):
    letters = [('C',0,proj(C)),('R',1,proj(R))]
    letters += [(str(k),k,e) for k,e in enumerate(E,1)]
    pools = [{} for _ in range(4)]
    identity = proj(W)
    pools[0][identity] = ''
    q = deque([(0,identity)])
    while q:
        k,a = q.popleft()
        if a not in pools[k]:
            continue
        b = full(a)
        for label,dk,l in letters:
            h = min(3,k+dk)
            v = product(l,b)
            if antichain_add(pools[h],v,label+pools[k][a]):
                q.append((h,v))
    # Verify the invariant from scratch: base and every one-letter
    # extension have a lower bound in the appropriate final pool.
    assert any(sub(a,identity) for a in pools[0])
    checks = 0
    for k,p in enumerate(pools):
        for a in p:
            b = full(a)
            for _,dk,l in letters:
                v = product(l,b)
                assert any(sub(u,v) for u in pools[min(3,k+dk)])
                checks += 1
    return pools,checks

enter, leave = [], []
for i in reps:
    x,r,s,t = V[i]
    enter.append([I[u,r,plus(1 << x,r),plus(t,u)] for u in range(4)])
    leave.append([
        tuple(W[I[x,q,plus(plus(plus(s,u),v),q),plus(T,x)]]
              if plus(S,x)==15 else 0 for v,q,S,T in V)
        for u in range(4)])

def excursion(a):
    f = full(a)
    out = []
    for j in range(len(reps)):
        m = 0
        for u in range(4):
            m |= image(f[enter[j][u]],leave[j][u])
        out.append(m)
    return tuple(out)

E = []
for depth in range(4):
    P,checks = paths(E)
    F = []
    for p in P[1:]:
        common = [(1 << n)-1]*len(reps)
        for a in p:
            common = [u & v for u,v in zip(common,excursion(a))]
        F.append(tuple(common))
    print("depth",depth,"path minima",list(map(len,P)),
          "verified generator inclusions",checks,"excursion sizes",
          [sum(m.bit_count() for m in full(f)) for f in F],flush=True)
    if E == F:
        break
    E = F if not E else [tuple(x & y for x,y in zip(a,b)) for a,b in zip(E,F)]
else:
    raise RuntimeError("no exact excursion fixed point")
print("same one- and two-advance invariant:",E[0]==E[1])

# A segment ends just after the next marked core vertex is introduced.
# Normalize its color 1 back to 0; the hub color 3 is fixed.
idx = [i for i,(x,r,s,t) in enumerate(V) if x==0 and s & 8]
rho = act((1,2,0,3))
target = [rho[i] for i in idx]
mark = []
for x,r,s,t in V:
    possible = W[I[1,r,plus(plus(1 << x,r),3),plus(t,1)]] if plus(s,1)==15 else 0
    mark.append(sum(1 << j for j,v in enumerate(target) if possible >> v & 1))

bags = []
for pool in P:
    b = {}
    for a,w in pool.items():
        f = full(a)
        antichain_add(b,product([f[i] for i in idx],mark),w)
    bags.append(b)
items = [(k,a,w) for k,b in enumerate(bags) for a,w in b.items()]
print("marked states",len(idx),"segment minima",list(map(len,bags)),flush=True)
ks = np.array([k for k,a,w in items])
T = np.array([[sum(1 << j for j,row in enumerate(a) if row >> h & 1)
               for h in range(len(idx))] for k,a,w in items],dtype=np.uint64)
hist = np.zeros(len(idx)+1,dtype=np.int64)
weakest = None
for k,a,w in items:
    for l,b,z in items:
        ab = np.array(product(a,b),dtype=np.uint64)
        # Number of first-interface states on a compatible closed walk.
        cnt = np.count_nonzero(ab[None,:] & T,axis=1)
        legal = np.flatnonzero(k+l+ks>=3)
        hist += np.bincount(cnt[legal],minlength=len(hist))
        h = legal[int(np.argmin(cnt[legal]))]
        cand = (int(cnt[h]),w,z,items[h][2])
        if weakest is None or cand<weakest:
            weakest = cand
print("legal ordered triples",int(hist.sum()),"empty",int(hist[0]),
      "least number of closing initial states",weakest[0],
      "triples attaining that minimum",int(hist[weakest[0]]),
      "one weakest word triple",weakest[1:])
```
