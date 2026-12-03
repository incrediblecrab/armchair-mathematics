```python
from itertools import combinations
from functools import reduce
from operator import xor
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def label(x):
    return reduce(xor, (i % 4 for i in bits(x)), 0)

def signature(w, d):
    assert len(set(w)) == 6 and all(x.bit_count() == d for x in w)
    return [(label(x) ^ label(y), d - (x & y).bit_count(), j == i+1)
            for i, x in enumerate(w) for j, y in enumerate(w) if i < j]

def check(w, d, targets):
    sig = signature(w, d)
    assert all((s == 0 or h != targets[s-1]) == edge for s,h,edge in sig)
    assert all(s == 0 or h == 1 for s,h,edge in sig if edge)
    assert [label(w[i]) == label(w[i+1]) for i in range(5)] == [True,False,True,False,True]

class Ground:
    def __init__(self, d, n):
        self.V = V = [sum(1 << i for i in C) for C in combinations(range(4*n), d)]
        x = np.array(V, np.uint32)
        self.lab = lab = np.array([label(v) for v in V], np.uint8)
        self.L = [sum(1 << i for i in np.flatnonzero(lab == c).tolist()) for c in range(4)]
        self.df = lab[:,None] ^ lab
        pop = np.fromiter((i.bit_count() for i in range(1024)), np.uint8)
        self.h = np.empty((len(x),len(x)), np.uint8)
        for i in range(0,len(x),64):
            z = x[i:i+64,None] & x
            self.h[i:i+64] = d-pop[z&1023]-pop[(z>>10)&1023]
        self.near = self.pack((self.h == 1) & (self.df != 0))
        reps = {}
        cm = [sum(1<<i for i in range(c,4*n,4)) for c in range(4)]
        for i,v in enumerate(V):
            reps.setdefault(tuple((v&m).bit_count() for m in cm), i)
        self.reps = list(reps.values())
    def pack(self, mat):
        return [int.from_bytes(row.tobytes(), 'little') for row in np.packbits(mat,axis=1,bitorder="little")]
    def search(self, targets):
        B = self.pack(self.h == np.array([255,*targets],np.uint8)[self.df])
        L,lab,N = self.L,self.lab,self.near
        for p in self.reps:
            for r in bits(B[p]):
                pr = B[p] & B[r]
                for q in bits(N[r] & L[lab[p]]):
                    prq = pr & B[q]
                    for t in bits(prq):
                        fs = prq & L[lab[t]]
                        for s in bits(N[t] & L[lab[r]] & B[p] & B[q]):
                            us = fs & B[s]
                            if us:
                                u = (us & -us).bit_length()-1
                                return [self.V[i] for i in (p,q,r,s,t,u)]
        return None

templates = {}
for d,targets in [(2,[(2,2,2)]), (3,[(2,2,3),(2,3,3),(3,3,3)]),
                  (4,[(3,3,4),(3,4,4)])]:
    missing = list(targets)
    for n in range(d//2+1,d+2):
        if not missing:
            break
        g = Ground(d,n)
        for a in list(missing):
            w = g.search(a)
            if w is None:
                continue
            check(w,d,a)
            templates[a] = (d,n,w)
            missing.remove(a)
            print("template",a,"d,n",d,n,"masks",*[f"{v:x}" for v in w],
                  "labels",*[label(v) for v in w],flush=True)
        del g
    print("missing",missing,flush=True)

# Inflate the four sites p | qr | st | u, never separating a distance-one edge.
# Per step of size 2, each site receives two fresh atoms of its own colour;
# this increases the three prescribed distances by 2 without changing labels.
def inflate(t, d):
    h = min(t)
    h0 = 2+h%2
    base = tuple(v-(h-h0) for v in t)
    d0,n0,w0 = templates[base]
    w = list(w0)
    n = n0
    for _ in range((h-h0)//2):
        for i,c in enumerate((0,1,1,2,2,3)):
            w[i] |= (1<<(4*n+c)) | (1<<(4*(n+1)+c))
        n += 2
    extra = d-(d0+h-h0)
    assert extra >= 0
    common = ((1<<extra)-1) << (4*n)
    w = [v|common for v in w]
    n += (extra+3)//4
    check(w,d,t)
    assert max(w).bit_length()<=4*n
    return n

cnt = 0
overhead = -100
for d in range(4,65):
    for h in range(2,d+1):
        for t in [(h,h,h)] + ([(h,h,h+1),(h,h+1,h+1)] if h<d else []):
            if tuple(v-(h-(2+h%2)) for v in t) not in templates:
                continue
            n = inflate(t,d)
            overhead = max(overhead,n-d)
            cnt += 1
print("exact inflated P6 certificates checked",cnt,"largest n-d",overhead,
      "uniform all-d upper bound on n-d",max(n-d for d,n,w in templates.values()))
```
