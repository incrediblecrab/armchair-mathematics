```python
import math
import numpy as np
from sympy import primerange

def interval(lo, hi):
    return ((1 << (hi-lo+1))-1) << lo if lo <= hi else 0

def positions(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def setup(n):
    m = n-3
    root = list(range(n+1))
    def find(k):
        while root[k] != k:
            k = root[k]
        return k
    def tie(i, j):
        i, j = sorted((find(i), find(j)))
        root[j] = i
    for p in (4127, 4129):
        if m <= 2*p <= n:
            for i in range(n-2*p+1):
                tie(i, i+p)
                tie(i, i+2*p)
    if m <= 8259 <= n:
        for i in range(n-8259+1):
            tie(i, i+8259)
            tie(i+2753, i+5506)
    root = list(map(find, range(n+1)))
    aliases = [(k, 1 << k, 1 << v) for k,v in enumerate(root) if k != v]
    def canonical(mask):
        for k,b,v in aliases:
            if mask & b:
                mask = (mask ^ b) | v
        return mask
    known = canonical(interval(0,n-8147) | interval(8147,n) |
                      interval(4111,n-4111))
    supports = {}
    for p in map(int, primerange(3001,8147)):
        a,r = divmod(m,p)
        if p in (4111,4127,4129) or a not in (1,2) or r+3 >= p:
            continue
        supports[p] = canonical(sum(interval(j*p,j*p+r+3) for j in range(a+1)))
    plan = []
    while supports:
        p = min(supports, key=lambda p: ((supports[p] & ~known).bit_count(),-p))
        support = supports.pop(p)
        plan.append((p,support & ~known))
        known |= support
        if p == 3119:
            break
    return root, plan

def matrix(n,p,root):
    a,r = divmod(n-3,p)
    c = [1]
    for i in range(1,r+1):
        c.append((-c[-1]*(r-i+1)*pow(i,-1,p)) % p)
    pad = [0]*3+c+[0]*3
    base = np.array([pad[3-s:3-s+r+4] for s in range(4)], dtype=np.int64).T
    A = np.zeros((n+1,4), dtype=np.int64)
    for j in range(a+1):
        ix = root[j*p:j*p+r+4]
        np.add.at(A, ix, ((-1)**j*math.comb(a,j))*base)
    return A % p

ONE = sum(1 << (16*j) for j in range(4))
GUARD = np.uint64(ONE << 15)
def pack(row):
    return np.uint64(sum(int(v) << (16*j) for j,v in enumerate(row)))

def plus(x,y,p):
    z = x+y
    flags = ((z+np.uint64((32768-p)*ONE)) & GUARD) >> np.uint64(15)
    return z-flags*np.uint64(p)

def sums(A,p):
    out = np.zeros(1 << len(A), dtype=np.uint64)
    for i,row in enumerate(A):
        h = 1 << i
        out[h:2*h] = plus(out[:h],pack(row),p)
    return out

def expand(mask,indices):
    return sum(1 << indices[j] for j in positions(mask))

def join(n,p,new,root,parents):
    A = matrix(n,p,root)
    free = list(positions(new))
    # A branch is the full bitset of its already assigned one-valued roots.
    h = (len(free)+1)//2
    L,R = free[:h],free[h:]
    S = sums(A[L],p)
    order = np.argsort(S,kind="stable")
    K = np.append(S[order],np.uint64(2**64-1))
    del S
    V = sums((-A[R]) % p,p)
    out = []
    for z in parents:
        ix = list(positions(z))
        target = pack((-A[ix].sum(axis=0)) % p)
        want = plus(V,target,p)
        lo = np.searchsorted(K,want)
        hits = np.flatnonzero(K[lo] == want)
        hi = np.searchsorted(K,want[hits],side="right")
        for y,stop in zip(hits,hi):
            base = z | expand(int(y),R)
            for x in order[lo[y]:stop]:
                out.append(base | expand(int(x),L))
    assert 0 in out and len(set(out)) == len(out)
    return out

for n in range(8256,8262):
    root,plan = setup(n)
    print("SCHEDULE",n,[(p,b.bit_count()) for p,b in plan
                         if b.bit_count()>36 or p in (3889,3137,3121,3119)],
          flush=True)
    parents = [0]
    history = []
    for p,new in plan:
        d = new.bit_count()
        if d > 36 or len(parents)*(1 << (d//2)) > 2**23:
            print("STOP BEFORE",n,p,d,"parents",len(parents),flush=True)
            break
        parents = join(n,p,new,root,parents)
        history.append((p,d,len(parents)))
        if p == 3137:
            break
    print("EXACT",n,history,flush=True)
    if len(parents) <= 12:
        print("PARENT ONE-INDICES",n,[list(positions(z)) for z in parents],flush=True)
```
