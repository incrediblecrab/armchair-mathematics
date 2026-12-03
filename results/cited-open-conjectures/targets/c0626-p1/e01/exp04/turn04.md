```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import math
import time
import numpy as np

start = time.monotonic()
powers = np.array([1, 2, 4], dtype=np.int32)
bits = np.array([[(v >> j) & 1 for j in range(3)] for v in range(8)],
                dtype=np.int32)
B = np.array(list(product(range(2), repeat=9)), dtype=np.int32).reshape(-1,3,3)
ALL = (1 << 512) - 1

# cover[v][mask] is a 512-bit set of lifts: B*v belongs to mask over F_2.
cover = []
for v in bits:
    images = ((B @ v) & 1) @ powers
    atoms = [sum(1 << int(i) for i in np.flatnonzero(images == a)) for a in range(8)]
    tab = [0]*256
    for m in range(1,256):
        low = m & -m
        tab[m] = tab[m ^ low] | atoms[low.bit_length()-1]
    cover.append(tab)

@lru_cache(None)
def weight_table(entries):
    P = np.array(entries, dtype=np.int32).reshape(3,3)
    images = ((bits @ P.T) & 1) @ powers
    tab = np.zeros((7,8), dtype=np.uint8)
    for degree, carry, image in product(range(7),range(8),range(8)):
        if any(e.bit_count() + (carry ^ image ^ int(images[e])).bit_count()
               == 6-degree for e in range(8)):
            tab[degree,carry] |= 1 << image
    return tab

@lru_cache(None)
def triples(r):
    return np.indices((r,r,r), dtype=np.int32).reshape(3,-1).T.copy()

@lru_cache(maxsize=256)
def normalized_y(r, mod, a, b, c, rhs):
    if mod == 1:
        return triples(r)
    d = (a,b,c)
    pivot = next(i for i,t in enumerate(d) if t & 1)
    assert d[pivot] == 1
    i,j = [u for u in range(3) if u != pivot]
    u,v,z = np.indices((r,r,r//mod), dtype=np.int32).reshape(3,-1)
    out = np.empty((len(u),3), dtype=np.int32)
    out[:,i],out[:,j] = u,v
    out[:,pivot] = ((rhs-d[i]*u-d[j]*v) % mod) + mod*z
    return out

def admissible_y(r, d, rhs):
    g = math.gcd(r,*d)
    if rhs % g:
        return None
    mod = r//g
    if mod == 1:
        return triples(r)
    reduced = [z//g for z in d]
    inv = pow(next(z for z in reduced if z & 1), -1, mod)
    return normalized_y(r,mod,*[(z*inv)%mod for z in reduced],(rhs//g*inv)%mod)

def liftset(keys,mask):
    tmp = np.zeros(8, dtype=np.uint8)
    np.bitwise_or.at(tmp,keys,mask)
    ans = 0
    for v,m in enumerate(tmp):
        ans |= cover[v][m]
        if ans == ALL:
            break
    return ans

def classify(P,r):
    # For A=P+rB, y=y0+r*eta, write x=x0+r*xi.
    # xi = carry + B*(y0+cv*1) + P*eta in F_2^3.
    table = weight_table(tuple(map(int,(P & 1).ravel())))
    colsum = P.sum(0)
    d = tuple(map(int,colsum-1))
    total = int(colsum.sum())
    def evaluate(mark):
        h,cu,f,cv = mark
        m = sum(mark)
        Y = admissible_y(r,d,m-3*cu-cv*total)
        if Y is None:
            return 0,0
        ys = Y.sum(1, dtype=np.int32)
        parity = ((ys+h+cu+f)&1) == 0
        if m:
            Y,ys = Y[parity],ys[parity]
        W = Y + cv
        neg = -(W @ P.T) - cu
        neg[:,0] -= (f+cv)*r
        x0 = neg & (r-1)
        degree = (x0.sum(1, dtype=np.int32)+ys+m)//r
        carry = ((neg//r)&1) @ powers
        keys = (W & 1) @ powers
        masks = table[degree,carry]
        if m:
            return liftset(keys,masks),0
        a = liftset(keys[parity],masks[parity])
        return a, a if a == ALL else a | liftset(keys[~parity],masks[~parity])
    bare, ignoring = evaluate((0,0,0,0))
    signatures = {0: ALL ^ bare} if bare != ALL else {}
    for i,mark in enumerate(((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))):
        if not signatures:
            break
        hit,_ = evaluate(mark)
        new = {}
        for sig,s in signatures.items():
            if s & hit:
                new[sig | (1 << i)] = s & hit
            if s & ~hit:
                new[sig] = s & ~hit
        signatures = new
    return ALL ^ ignoring, signatures

roots = [bits[list(c)].T for c in combinations(range(1,8),3) if c[0]^c[1]^c[2]]
assert len(roots) == 28
parents = roots
for r in (2,4,8,16,32):
    q = 2*r
    ordered = 168*(q//2)**9
    signatures = Counter()
    hardcount = 0
    children = []
    failed = None
    for P in parents:
        hard,sigs = classify(P,r)
        hardcount += 6*hard.bit_count()
        for sig,s in sigs.items():
            signatures[sig] += 6*s.bit_count()
        if sigs.get(0) and failed is None:
            s = sigs[0]
            failed = (P + r*B[(s & -s).bit_length()-1]).tolist()
        if q < 64:
            while hard:
                low = hard & -hard
                children.append(P + r*B[low.bit_length()-1])
                hard ^= low
    nonbare = sum(signatures.values())
    print("q",q,"ordered",ordered,"unmarked",ordered-nonbare,
          "no unmarked even ignoring parity",hardcount,
          "min >=2 marks",signatures[0],"example if any",failed)
    print("among nonbare, exact successful singleton signatures (1=h,2=cu,4=f0,8=cv):",
          dict(sorted(signatures.items())), "seconds",round(time.monotonic()-start,1),flush=True)
    if q <= 16:
        assert (nonbare,hardcount) == {4:(3456,720),8:(27648,3456),16:(221184,27648)}[q]
    if failed is not None:
        break
    parents = children
```
