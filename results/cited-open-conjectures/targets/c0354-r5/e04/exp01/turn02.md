```python
from math import comb
from collections import defaultdict
from time import monotonic
import random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

pairs = ([(1,q) for q in range(1,8)] + [(2,q) for q in range(2,12)] +
         [(3,q) for q in range(3,14)] + [(4,q) for q in (4,5,6,7,15)] +
         [(5,q) for q in (5,6,7)])
assert len(set(pairs)) == 36
pairs.sort(key=lambda t: (min(abs(2*t[1]-3*t[0]), abs(t[1]-4*t[0])), t))

def L(a,r):
    return sum(comb(a,j) for j in range(r+1))
def prod(p,q):
    return [L(p+2*i,i)*L(q+8-2*i,4-i) for i in range(5)]
def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def ids(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

P = np.array([[(w & ((1<<k)-1)).bit_count() for k in range(9)]
              for w in range(256)],dtype=np.int16)
D = np.maximum.reduce([P[:,k,None]+P[None,:,k]-k for k in range(9)])
R = [(a,w,b) for a in range(4) for b in range(4-a) for w in range(256)
     if D[w,w] >= max(2*a,2*b+2*w.bit_count()-8)]
a,w,b = np.array(R).T
z = b+P[w,8]
bad = D[w[:,None],w] < np.maximum(a[:,None]+a,z[:,None]+z-8)
groups = defaultdict(list)
for i,row in enumerate(bad):
    groups[bits(row)].append(i)
G = list(groups.values())
rep = [g[0] for g in G]
C = list(map(bits,bad[np.ix_(rep,rep)]))
N = len(C)
assert (len(R),N) == (694,521)
deg = [s.bit_count() for s in C]
def wt(p,q):
    return np.array([sum(comb(p,R[i][0])*comb(q,R[i][2]) for i in g) for g in G],
                    dtype=np.int64)

# Every row is checked to be a clique of the conflict graph before use.
rows = set()
def add(row):
    t = tuple(sorted(row))
    if len(t)<2 or t in rows:
        return
    assert all((C[i]>>j)&1 for k,i in enumerate(t) for j in t[:k])
    rows.add(t)

rng = random.Random(883)
for p,q in pairs:
    W = wt(p,q).tolist()
    for sign in (-1,1):
        order = sorted(range(N),key=lambda i:(-W[i],sign*deg[i],rng.random()))
        bins, avail = [], []
        for i in order:
            bit = 1<<i
            for j,s in enumerate(avail):
                if s & bit:
                    bins[j].append(i)
                    avail[j] &= C[i]
                    break
            else:
                bins.append([i])
                avail.append(C[i])
        for v,s in zip(bins,avail):
            while s:
                i = max(ids(s),key=lambda i:(deg[i],-i))
                v.append(i)
                s &= C[i]
            add(v)

def matrix():
    rr = sorted(rows)
    ix = np.fromiter((i for t in rr for i in t),dtype=np.int32)
    ptr = np.array([0]+[len(t) for t in rr],dtype=np.int32).cumsum()
    return csr_matrix((np.ones(len(ix),dtype=np.int64),ix,ptr),shape=(len(rr),N))

def separate(x):
    before = len(rows)
    pos = sum(1<<i for i in range(N) if x[i]>1e-8)
    for it in range(3):
        tie = [rng.random() for _ in range(N)]
        score = [(round(float(x[i]),8), (deg[i] if it==0 else 0), tie[i]) for i in range(N)]
        for i in ids(pos):
            row = [i]
            s = C[i] & pos
            while s:
                j = max(ids(s),key=score.__getitem__)
                row.append(j)
                s &= C[j]
            if sum(x[j] for j in row)>1+1e-7:
                add(row)
    return len(rows)-before

def certificate(A,W,duals):
    # For any nonnegative integer multipliers y, each compatible clique has
    # weight <= (sum y + sum_i (scale*w_i - (A.T*y)_i)_+) / scale.
    scale = 10**6
    y = np.maximum(0,np.rint(-scale*duals)).astype(np.int64)
    assert int(y.max(initial=0))*A.shape[0] + scale*int(W.sum()) < 2**62
    deficit = np.maximum(0,scale*W-A.T@y)
    numerator = int(y.sum()) + int(deficit.sum())
    return numerator//scale

def witness(x,W,p,q):
    chosen = [i for i in range(N) if x[i]>0.999999 and W[i]>0]
    if sum(int(W[i]) for i in chosen)<=max(prod(p,q)):
        return False
    ts = [R[k] for i in chosen for k in G[i] if comb(p,R[k][0])*comb(q,R[k][2])]
    for a,v,b in ts:
        for c,w,d in ts:
            surplus = max((v&((1<<k)-1)).bit_count()+(w&((1<<k)-1)).bit_count()-k
                          for k in range(9))
            if surplus < max(a+c,b+d+v.bit_count()+w.bit_count()-8):
                return False
    value = sum(comb(p,a)*comb(q,b) for a,v,b in ts)
    assert value>max(prod(p,q))
    print("WINNING (p,q), weight, all products, types (u,mask,c):",
          (p,q),value,prod(p,q),ts,flush=True)
    return True

start = monotonic()
certified, pending = {}, []
print("initial verified conflict cliques:",len(rows),flush=True)
for p,q in pairs:
    W = wt(p,q)
    target = max(prod(p,q))
    floor_upper = int(W.sum())
    for iteration in range(7):
        if monotonic()-start > 235:
            break
        A = matrix()
        sol = linprog(-W,A_ub=A,b_ub=np.ones(A.shape[0]),bounds=(0,1),
                      method="highs-ds",options={"time_limit":10.0})
        if not sol.success:
            print("LP stopped:",p,q,sol.message,flush=True)
            break
        floor_upper = min(floor_upper,certificate(A,W,sol.ineqlin.marginals))
        if floor_upper<=target:
            certified[p,q] = floor_upper
            break
        if witness(sol.x,W,p,q):
            break
        if not separate(sol.x):
            break
    if (p,q) not in certified:
        pending.append((p,q,target,floor_upper))
    print("p q M certified-upper:",p,q,target,floor_upper,flush=True)
print("certified:",len(certified),"remaining (p,q,M,upper):",pending)
print("final verified conflict cliques:",len(rows))
```
