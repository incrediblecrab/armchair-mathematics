```python
import numpy as np
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb

# Binary point p is the nonzero vector with integer encoding p; its bit is 1<<p.
I = np.int64
FULL = (1 << 32) - 2
hyp = [sum(1 << p for p in range(1,32) if (a&p).bit_count()%2 == 0)
       for a in range(1,32)]
spaces = {FULL}
for h in hyp:
    spaces.update([u & h for u in spaces])
V = [sorted(u for u in spaces if u.bit_count() == 2**k-1) for k in range(6)]
assert list(map(len,V)) == [1,31,155,155,31,1]
basis = sum(1 << p for p in (1,2,4,8,16))
triangle = (FULL & ~sum(1 << p for p in range(1,8))) | sum(1<<p for p in (1,2,4))

def defining_inversion(s):
    ranks = {}
    for k, layer in enumerate(V):
        for u in layer:
            ranks.setdefault(s & u, k)
    fs = sorted(ranks, key=ranks.get)
    r = np.array([ranks[f] for f in fs])
    f = np.array(fs, dtype=np.uint32)
    le = (f[:,None] & f) == f[:,None]
    n = len(f)
    mu = np.eye(n, dtype=I)
    H = np.zeros((n,5),dtype=I)
    H[0,0] = 1
    for t in range(1,n):
        prev = np.flatnonzero(le[:t,t])
        mu[:,t] -= mu[:,prev].sum(axis=1)
        layers = [np.flatnonzero(le[:,t] & (r==j)) for j in range(r[t])]
        for u in prev:
            d = int(r[t]-r[u])
            prefix = 0
            for j in range(d):
                prefix += int(mu[u,layers[r[u]+j]].sum())
                H[t,j:] += (-1)**(d+1) * prefix * H[u,:5-j]
    m = abs(mu)
    A = int(m[0,-1])
    W = [int((m[0,r==j]*m[r==j,-1]).sum()) for j in (1,2,3)]
    W13 = int(m[0,r==1] @ m[np.ix_(r==1,r==3)] @ m[r==3,-1])
    B,C = sum(W)-3*A, W13-W[0]-W[2]+A
    assert H[-1].tolist() == [A,4*A+B,6*A+2*B+C,4*A+B,A]
    return (A,*W,W13), H[-1].tolist()

examples = [basis, basis | sum(1<<p for p in (3,7,9,13,24)), triangle, FULL]
checks = {s:defining_inversion(s) for s in examples}
print("Definition check: mask, (A,W1,W2,W3,W13), ascending H*")
for s,(w,h) in checks.items():
    print(hex(s),w,h,flush=True)

# First classify subsets with a distinguished ambient hyperplane. Its stabilizer
# acts as GL(4,2) on the hyperplane, and by the same map plus a translation outside.
def extend(b):
    out = [0]
    for v in b:
        out += [x^v for x in out]
    return out

maps = np.array([extend((a,b,c,d))
    for a in range(1,16) for b in range(1,16) if b!=a
    for c in range(1,16) if c not in (a,b,a^b)
    for d in range(1,16) if d not in (a,b,c,a^b,a^c,b^c,a^b^c)],dtype=np.uint8)
assert maps.shape == (20160,16)
lookup = {v.tobytes():i for i,v in enumerate(maps)}
inv = np.array([lookup[v.tobytes()] for v in maps.argsort(axis=1).astype(np.uint8)],dtype=np.int32)

def mask_tables(perm,dtype):
    one = np.ones(perm.shape[0],dtype=dtype)
    out = []
    for k in range(0,perm.shape[1],8):
        tab = np.zeros((len(one),256),dtype=dtype)
        for j in range(8):
            b = (one << perm[:,k+j].astype(dtype))[:,None]
            tab[:,1<<j:2<<j] = tab[:,:1<<j] | b
        out.append(tab)
    return out

lo,hi = mask_tables(maps,np.uint16)
trans = np.arange(16,dtype=np.uint8) ^ np.arange(16,dtype=np.uint8)[:,None]
tl,th = mask_tables(trans,np.uint16)
all16 = np.arange(65536,dtype=np.int32)
tc = (tl[:,all16&255] | th[:,all16>>8]).min(axis=0)
tr = np.unique(tc)
inner = np.full(65536,-1,dtype=np.int32)
norm = np.zeros(65536,dtype=np.int32)
outer = {}
samples, weights = [],[]
for t in range(0,65536,2):
    if inner[t] >= 0:
        continue
    orbit = lo[:,t&255] | hi[:,t>>8]
    io,first = np.unique(orbit,return_index=True)
    inner[io] = t
    norm[io] = inv[first]
    stab = np.flatnonzero(orbit==t)
    oc = np.full(65536,-1,dtype=np.int32)
    for d0 in tr:
        d = int(d0)
        if oc[d] < 0:
            images = tc[lo[stab,d&255] | hi[stab,d>>8]]
            oc[images] = d
    oc = oc[tc]
    assert oc.min() >= 0
    outer[t] = oc.astype(np.uint16)
    osizes,mult = np.unique(oc,return_counts=True)
    for d,m in zip(osizes,mult):
        samples.append(t | (int(d)<<16))
        weights.append(len(io)*int(m))
assert sum(weights) == 2**31
print("Distinguished-hyperplane orbits:",len(samples),flush=True)

# Forget the distinguished hyperplane by taking the smallest normalized key
# over all 31 choices. Count labeled restrictions by merging disjoint orbits.
samples = np.array(samples,dtype=np.uint32)
keys = np.full_like(samples,2**32-1)
outindex = np.zeros(65536,dtype=np.int32)
outindex[list(outer)] = np.arange(len(outer),dtype=np.int32)
otab = np.stack(list(outer.values()))
for h in hyp:
    b = []
    for p in range(1,32):
        if (h>>p)&1 and p not in extend(b):
            b.append(p)
    b.append(next(p for p in range(1,32) if not ((h>>p)&1)))
    perm = np.argsort(extend(b)).astype(np.uint8)[None,:]
    u = np.zeros_like(samples)
    for j,tab in enumerate(mask_tables(perm,np.uint32)):
        u |= tab[0,(samples>>(8*j))&255]
    low,high = u&65535,u>>16
    g = norm[low]
    d = lo[g,high&255] | hi[g,high>>8]
    t = inner[low]
    o = otab[outindex[t],d].astype(np.uint32)
    keys = np.minimum(keys,t.astype(np.uint32) | (o<<16))
mass = defaultdict(int)
for s,m in zip(keys,weights):
    mass[int(s)] += m
grouporder = 31*30*28*24*16
assert all(grouporder%m == 0 for m in mass.values())
reps = sorted(s for s in mass if not any((s & h)==s for h in hyp))
expected = sum(len(V[k])*(-1)**(5-k)*2**(comb(5-k,2)+(2**k-1)) for k in range(6))
assert sum(mass[s] for s in reps) == expected

# Bulk exact Mobius calculation on the active ambient subspaces.
# U is active iff S meets U\H for each hyperplane H of U.
def flags(ss):
    masks = np.array(ss,dtype=np.uint32)
    z = {}
    for i in range(6):
        for j in range(i+1,6):
            z[i,j] = np.array([[(v&u)==u for v in V[j]] for u in V[i]],dtype=I)
    live = [np.ones((len(ss),1),dtype=I)]
    for j in range(1,6):
        cuts = np.array([[u^v for v in V[j-1] if (v&u)==v] for u in V[j]],dtype=np.uint32)
        live.append(((masks[:,None,None]&cuts)!=0).all(axis=2).astype(I))
    lower = [live[0]]
    for j in range(1,6):
        lower.append(-live[j]*sum(lower[i] @ z[i,j] for i in range(j)))
    upper = [None]*5+[live[5]]
    for i in reversed(range(5)):
        upper[i] = -live[i]*sum(upper[j] @ z[i,j].T for j in range(i+1,6))
    assert np.array_equal(lower[5],upper[0])
    w = [abs(lower[5][:,0])]
    for i in (1,2,3):
        w.append(abs(lower[i]*upper[i]).sum(axis=1))
    # In a plane, sum_p |mu(p,plane)| = sum_L |L| - number of points.
    local = ((live[1] @ z[1,2])*live[2]) @ z[2,3] - live[1] @ z[1,3]
    w.append((local*abs(upper[3])).sum(axis=1))
    return list(map(lambda row:tuple(map(int,row)),zip(*w)))

assert flags(examples) == [checks[s][0] for s in examples]
rows = {}
for s,(A,U,V2,T,J) in zip(reps,flags(reps)):
    B,C = U+V2+T-3*A,J-U-T+A
    rows[s] = (Fraction(U*T,A*J),(A,U,V2,T,J),(A,B,C),B*B-4*A*C)
print("All subset orbits, spanning orbits, labeled spanning:",len(mass),len(reps),expected)
print("n : orbit count, minimum ratio, number attaining it")
for n in range(5,32):
    part = [rows[s][0] for s in reps if s.bit_count()==n]
    v = min(part)
    print(n,len(part),str(v),part.count(v))
v = min(row[0] for row in rows.values())
print("Global minimizers: point list, labeled orbit size, ratio, flags, gamma, discriminant")
for s in reps:
    if rows[s][0]==v:
        print([p for p in range(1,32) if (s>>p)&1],mass[s],*rows[s])
print("Stronger-inequality failures, negative discriminants:",
      sum(v[0]<1 for v in rows.values()),sum(v[3]<0 for v in rows.values()))
```
