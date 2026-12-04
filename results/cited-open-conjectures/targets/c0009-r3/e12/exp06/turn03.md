```python
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

rng = np.random.default_rng(4705403)
A, T, N, B = 54, 12, 132, 96
blue = np.array([[4 <= abs(i-j) <= 7 for j in range(11)] for i in range(11)])
assert blue.sum() == 44 and not np.trace(np.linalg.matrix_power(blue.astype(int), 3))

def endpoint(w):
    # All pairs of a given gap are independent. Read both inner maxima
    # before updating either one. w has one explicit vertex order per row.
    b, n = w.shape
    L = np.ones_like(w, dtype=np.uint8)
    R = np.ones_like(L)
    for d in range(1, n):
        diff = np.abs(w[:, :-d] - w[:, d:])
        ok = (diff <= 3) | (diff >= 8)
        f = (1 + R[:, d:]) * ok
        r = (1 + L[:, :-d]) * ok
        np.maximum(L[:, :-d], f, out=L[:, :-d])
        np.maximum(R[:, d:], r, out=R[:, d:])
    return L, R

def evaluate(w):
    L, R = endpoint(w)
    m = np.maximum(L.max(axis=1), R.max(axis=1)).astype(int)
    # Exact maximum determines the primary objective. Near-maximal
    # endpoint counts only break ties and are not an avoidance test.
    near = sum((L >= m[:,None]-i).sum(axis=1) +
               (R >= m[:,None]-i).sum(axis=1) for i in range(3))
    return m, m + near / (6*N+1)

def expand(order, weights):
    return np.stack([np.repeat(p, z) for p,z in zip(order,weights)])

def direct(w):
    n = len(w)
    f = [[1]*n for _ in range(n)]
    r = [[1]*n for _ in range(n)]
    for d in range(1,n):
        for i in range(n-d):
            j = i+d
            if blue[w[i],w[j]]:
                continue
            f[i][j] = 1+max(r[k][j] for k in range(i+1,j+1))
            r[i][j] = 1+max(f[i][k] for k in range(i,j))
    return max(map(max,f)), max(map(max,r))

for _ in range(12):
    w = rng.integers(11,size=(1,18),dtype=np.int8)
    l,r = endpoint(w)
    assert (l.max(),r.max()) == direct(w[0])

# First determine exactly which uniform split ratios can be rejected
# without choosing the run order, by retaining floor(weight/g) g-blocks.
# The same test applies to heterogeneous splits when all sites retain
# at least the printed number of g-blocks.
for low in range(1,7):
    cert = []
    for g in range(2,13):
        q = low//g + (12-low)//g
        k = (54+g-1)//g
        if 11*q >= k and 22*q*q < comb(11*q-k+2,2):
            cert.append((g,q,k,22*q*q,comb(11*q-k+2,2)))
    print("uniform split", (low,12-low), "order-independent certificates",cert)
print("A length-10 path on 5-blocks guarantees only 50, not 54.",flush=True)

base = np.array([0,3,2,1,4,5,6,9,8,7,10],dtype=np.int8)
def initialize(mode):
    p = []
    for b in range(B):
        if b%4==0:
            s = np.tile(base,2)
            rng.shuffle(s)
        elif b%4==1:
            e = rng.choice([-1,1])
            second = (rng.integers(11)+e*np.arange(11))%11
            mask = rng.permutation(22)<11
            s = np.empty(22,dtype=np.int8)
            s[mask],s[~mask] = np.arange(11),second
        elif b%4==2:
            s = np.concatenate([np.tile(z,2) for z in (base[:4],base[4:7],base[7:])])
        else:
            s = np.repeat(base,2)
        p.append(s)
    p = np.array(p,dtype=np.int8)
    t = np.full_like(p,6)
    if mode != 'equal':
        for s,z in zip(p,t):
            for x in range(11):
                i,j = np.flatnonzero(s==x)
                v = rng.integers(1,12)
                z[i],z[j] = v,12-v
    return p,t

def move(p,t,mode):
    q,u = p.copy(),t.copy()
    for b in range(B):
        s,z = q[b],u[b]
        h,k = sorted(rng.choice(22,size=2,replace=False))
        move = rng.integers(8 if mode=='equal' else 12)
        if move < 3:
            s[h],s[k] = s[k],s[h]
            z[h],z[k] = z[k],z[h]
        elif move < 5:
            direction = rng.choice([-1,1])
            s[h:k+1] = np.roll(s[h:k+1], direction)
            z[h:k+1] = np.roll(z[h:k+1], direction)
        elif move < 7:
            s[h:k+1] = s[h:k+1][::-1]
            z[h:k+1] = z[h:k+1][::-1]
        elif move==7:
            x,y = s[h],s[k]
            ix,iy = s==x,s==y
            s[ix],s[iy] = y,x
        else:
            i,j = np.flatnonzero(s==s[h])
            v = rng.integers(1,12) if move==11 else np.clip(z[i]+rng.choice([-2,-1,1,2]),1,11)
            z[i],z[j] = v,12-v
    return q,u

bestlist = []
for mode,budget in [('equal',45),('unequal',148)]:
    start = monotonic()
    p,t = initialize(mode)
    m,c = evaluate(expand(p,t))
    best = int(m.min())
    j = int(m.argmin())
    bp,bt = p[j].copy(),t[j].copy()
    bc = c[j]
    steps = 0
    while monotonic()-start < budget and best >= A:
        q,u = move(p,t,mode)
        new,cc = evaluate(expand(q,u))
        tau = (0.25 + 1.7*(1-(steps%128)/128)**2) * np.tile([0.45,0.8,1.3,1.9], B//4)
        take = np.log(rng.random(B)) < (c-cc)/tau
        p[take],t[take],m[take],c[take] = q[take],u[take],new[take],cc[take]
        j = int(np.argmin(cc))
        if cc[j]<bc:
            best,bc,bp,bt = int(new[j]),cc[j],q[j].copy(),u[j].copy()
        steps += 1
        if steps%128==0:
            # Keep independent trajectories as well as perturbing the incumbent.
            p[:B//3],t[:B//3],m[:B//3],c[:B//3] = bp,bt,best,bc
    w = np.repeat(bp,bt)
    assert len(w)==N and np.all(np.bincount(w,minlength=11)==T)
    fr = direct(w)
    assert max(fr)==best
    print("mode",mode,"scored",B*(steps+1),"best",best,"F,R",fr,
          "runs",list(zip(bp.tolist(),bt.tolist())),flush=True)
    bestlist.append(w)
    if best<A: break

# An order-free necessary test at a cut: for p chosen prefix vertices
# and q chosen suffix vertices, alternating 26 column/row peel pairs
# delete at most pq-(p-26)(q-26) red edges (p,q>26). Every survivor
# extends to 54 vertices across this cut. Optimize over subsets of
# whole prefix/suffix residue classes; best suffix is a sign test.
bits = ((np.arange(2048)[:,None] >> np.arange(11))&1).astype(np.int32)
def cut_test(w):
    cnt = np.zeros(11,dtype=int)
    best = None
    for cut in range(1,len(w)):
        cnt[w[cut-1]] += 1
        if not 27<=cut<=len(w)-27: continue
        x = bits*cnt
        p = x.sum(axis=1)
        coeff = p[:,None]-26-x@blue
        y = (coeff>0)*(T-cnt)
        q = y.sum(axis=1)
        deficit = (coeff*y).sum(axis=1)-26*(p-26)
        deficit[(p<=26)|(q<=26)] = -100000
        k = int(deficit.argmax())
        if best is None or deficit[k]>best[0]:
            best = (int(deficit[k]),cut,x[k].tolist(),y[k].tolist())
    return best
for w in bestlist:
    print("best cut rectangle (positive rules out avoidance)",cut_test(w),flush=True)
```
