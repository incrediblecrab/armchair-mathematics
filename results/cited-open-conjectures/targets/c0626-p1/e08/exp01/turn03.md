```python
import itertools as it
import json, zlib, base64
from collections import Counter
from functools import lru_cache
import numpy as np

@lru_cache(None)
def digits(c):
    return np.array(list(it.product(range(3), repeat=c)), dtype=np.int16).reshape(3**c,c)

def admissible(E):
    c = len(E[0])
    z = digits(c)
    b = (-z @ np.array(E, dtype=np.int16).T) % 3
    q = np.concatenate((b,z), axis=1)
    lengths = q.sum(axis=1)
    if np.any(lengths == 15):
        return False
    small = q[(lengths == 3) | (lengths == 6)]
    return not any(np.any(np.all(small+t <= 2,axis=1)) for t in q[lengths == 3])

def normalize(E):
    r,c = len(E),len(E[0])
    T = tuple(zip(*E)) if c <= r else E
    groups = {}
    for row in T:
        groups.setdefault((row.count(1),row.count(2)),[]).append(row)
    choices = [tuple(set(it.permutations(groups[k]))) for k in sorted(groups)]
    best = min(tuple(sorted(zip(*it.chain.from_iterable(blocks)))) for blocks in it.product(*choices))
    return best if c <= r else tuple(zip(*best))

def orbit(E,seen):
    pending = [E]
    seen.add(E)
    while pending:
        A = pending.pop()
        c = len(A[0])
        for i,row in enumerate(A):
            if i and row == A[i-1]:
                continue
            for j,s in enumerate(row):
                if not s:
                    continue
                t = tuple(s*(1 if k==j else row[k])%3 for k in range(c))
                B = normalize(tuple(t if h==i else tuple(
                    ((0 if k==j else a[k])-a[j]*t[k])%3 for k in range(c))
                    for h,a in enumerate(A)))
                if B not in seen:
                    seen.add(B)
                    pending.append(B)

def extensions(E):
    A = tuple(sorted(E))
    ns = [len(list(g)) for _,g in it.groupby(A)]
    for blocks in it.product(*(it.combinations_with_replacement(range(3),n) for n in ns)):
        v = tuple(it.chain.from_iterable(blocks))
        if sum(v)%3 == 1:
            yield tuple(row+(x,) for row,x in zip(A,v))

def extras(d):
    r = d+1
    reps = [tuple(() for _ in range(r))]
    for m in range(r+1,11):
        seen,tested,nxt = set(),set(),[]
        for E in reps:
            for A in extensions(E):
                key = normalize(A)
                if key not in seen and key not in tested:
                    tested.add(key)
                    if admissible(key):
                        nxt.append(key)
                        orbit(key,seen)
        reps = nxt
    return [[sum(col[i]*3**(i-1) for i in range(1,r)) for col in zip(*E)] for E in reps]

@lru_cache(None)
def tables(d):
    n = 3**d
    a = np.arange(n,dtype=np.int16)
    add = np.zeros((n,n),dtype=np.int16)
    neg = np.zeros(n,dtype=np.int16)
    for i in range(d):
        p = 3**i
        v = (a//p)%3
        add += ((v[:,None]+v)%3)*p
        neg += ((-v)%3)*p
    return add,neg

def layers(U,d,copies):
    add,neg = tables(d)
    R = np.zeros((len(U)*copies+1,len(neg)),dtype=bool)
    R[0,0] = True
    for i,g in enumerate(U*copies):
        R[1:i+2] |= R[:i+1,add[neg[g]]]
    return R

allE = [extras(d) for d in range(4,8)]
assert list(map(len,allE)) == [1,21,108,51]
payload = b''.join(np.asarray(v,dtype='<u2').tobytes() for v in allE)
print("Core extras, dimension 4..7, uint16 little endian base85(zlib):",
      base64.b85encode(zlib.compress(payload,9)).decode(), flush=True)
for d,Es in enumerate(allE,4):
    add,neg = tables(d)
    sizes,left,nh = [],Counter(),[]
    for E in Es:
        U = [0]+[3**i for i in range(d)]+E
        R = layers(U,d,2)
        assert not R[15,0]
        H = ~R
        sizes.append(H[10:16].sum(axis=1))
        if d==7:
            hs = np.flatnonzero(H[14])
            left[0] += len(hs)
            for j in (4,3,2,1):
                xs = np.flatnonzero(H[15-j])
                counts = H[14-j,add[np.ix_(hs,xs)]].sum(axis=1)
                hs = hs[counts >= max(10-j,j+1)]
                left[j] += len(hs)
            nh.append(len(hs))
    print("dimension",d,"R10..15 holes min/max",np.min(sizes,axis=0).tolist(),
          np.max(sizes,axis=0).tolist(),"full layer counts",(np.array(sizes)==0).sum(axis=0).tolist())
    if d==7:
        print("rank 7 core-h remaining after j=0,4,3,2,1",
              [left[j] for j in (0,4,3,2,1)],"histogram",sorted(Counter(nh).items()))

U = [0]*7+[1,3,9]
W = [0]+[3**i+a for i in range(3,7) for a in (0,1)]
add,neg = tables(7)
F = np.zeros((21,2187),dtype=np.int64)
F[0,0] = 1
for i,g in enumerate(U*2):
    F[1:i+2] += F[:i+1,add[neg[g]]]
ws = [(0,0)]
for g in W:
    ws += [(j+1,int(add[b,g])) for j,b in ws]
print("sharp control, singleton subsets",len(ws),"N15",
      sum(int(F[15-j,neg[b]]) for j,b in ws))
```
