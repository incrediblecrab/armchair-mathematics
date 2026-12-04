```python
from itertools import combinations, permutations
from collections import Counter

# Exactly nine formal types have m_i >= 48. At scale 16 these give
# three packets each in C4^5. Of the three remaining types, either
# one supplies two packets or at least two supply one packet:
# 27*16 + 12*15 + 16 = 628 < 635. Screen BOTH alternatives.
# No assumption about a quotient map or coincident reduced labels.
def xorall(seq):
    x = 0
    for v in seq:
        x ^= v
    return x

def subs(cols):
    out = [0]
    for v in cols:
        out += [x ^ v for x in out]
    return out

def orbits(r):
    free = [x for x in range(1 << (r+1)) if x.bit_count() % 2 and x.bit_count() > 1]
    pool = set(combinations(free, 8-r))
    maps = [{x:xorall(1 << p[i] for i in range(r+1) if x >> i & 1)
             for x in free} for p in permutations(range(r+1))]
    while pool:
        a = min(pool)
        orb = {tuple(sorted(f[x] for x in a)) for f in maps}
        pool -= orb
        yield a,len(orb)

FULL = (1 << 1024)-1
rep = sum(1 << (1024*j) for j in range(20))
ALL = FULL*rep
def enc(p,h):
    return sum((((p>>j)&1)+2*((h>>j)&1)) << (2*j) for j in range(5))
def twice(g):
    return (g & 341) << 1

# Group elements are five base-four digits. Rotate within a digit
# without carrying into the next digit or the next length layer.
rot = {}
for size in (1,20):
    many = 1 if size == 1 else rep
    tab = []
    for g in range(1024):
        ops = []
        for j in range(5):
            stride = 4**j
            a = (g >> (2*j)) & 3
            if a:
                low = sum(1 << x for x in range(1024) if (x//stride)%4 < 4-a)
                ops.append((low*many,(FULL^low)*many,a*stride,(4-a)*stride))
        tab.append(ops)
    rot[size] = tab

def shift(x,ops):
    for l,h,a,b in ops:
        x = ((x & l)<<a) | ((x & h)>>b)
    return x

def triple(F,g):
    # Boolean support of (1+X)(1+X^2); keep layers 0 through 19.
    F |= (shift(F,rot[20][g]) << 1024) & ALL
    return F | ((shift(F,rot[20][twice(g)]) << 2048) & ALL)

def negative(g):
    return g ^ twice(g)

for g in range(1024):
    assert shift(1,rot[1][g]) == 1<<g
    assert shift(1<<negative(g),rot[1][g]) == 1

bydbl = {t:sum(1<<x for x in range(1024) if twice(x)==t)
         for t in {twice(x) for x in range(1024)}}
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def allowed(p,r):
    n = len(p)
    px = subs(p)
    layers = [set() for _ in range(n+1)]
    for s,x in enumerate(px):
        layers[s.bit_count()].add(x)
    A = [(1<<32)-1]*(1<<(n-r-1))
    for u,x in enumerate(px):
        w = u.bit_count()
        if x or w%2:
            continue
        carry = sum(((sum((p[i]>>j)&1 for i in range(n) if u>>i&1)//2)&1)<<j
                    for j in range(5))
        for t in (4,20):
            z = (t-w)//2
            if 0 <= z <= n:
                for v in layers[z]:
                    A[u>>(r+1)] &= ~(1<<(carry^v))
    return A

def parents(p,r):
    A = allowed(p,r)
    if not A[0]&1 or not all(A):
        return
    F0 = 1
    for a in p[:r+1]:
        F0 = triple(F0,enc(a,0))
    def visit(h,xs,F):
        if len(h) == len(p)-r-1:
            yield h,F
            return
        s = len(xs)
        low = p[r+1+len(h)]
        for v in range(32):
            nxt = [x^v for x in xs]
            if all(A[s+i]>>y&1 for i,y in enumerate(nxt)):
                yield from visit(h+(v,),xs+nxt,triple(F,enc(low,v)))
    yield from visit((),[0],F0)

for r,expected in [(4,155660),(5,706380)]:
    H = Counter()
    bounds = {}
    example = {}
    for extra,weight in orbits(r):
        p = (0,)+tuple(1<<i for i in range(r))+tuple(x>>1 for x in extra)
        for h,F in parents(p,r):
            # For t=4 or 20 and j=1,2 added packets, the negative
            # sum of their labels must miss BOTH core layers t-j.
            holes1 = FULL ^ (((F>>3072) | (F>>(19*1024))) & FULL)
            holes2 = FULL ^ (((F>>2048) | (F>>(18*1024))) & FULL)
            double_ok = holes1 & sum(mask for d,mask in bydbl.items() if holes2>>d&1)
            n1,n2 = holes1.bit_count(),double_ok.bit_count()
            # Negative labels x,y may coincide. For distinct x,y use
            # y in holes1 intersect (holes2-x). No 1024^2 matrix.
            pair = None
            if n2:
                x = (double_ok & -double_ok).bit_length()-1
                pair = (x,x)
            elif n1:
                for x in bits(holes1):
                    ys = holes1 & shift(holes2,rot[1][negative(x)])
                    if ys:
                        pair = (x,(ys&-ys).bit_length()-1)
                        break
            key = (bool(n1),bool(n2),pair is not None)
            H[key] += weight
            H['parents'] += weight
            H['single label assignments'] += weight*n1
            H['double label assignments'] += weight*n2
            for k,v in [('single',n1),('double',n2)]:
                lo,hi = bounds.get(k,(1024,0))
                bounds[k] = min(v,lo),max(v,hi)
            if pair and key not in example:
                labels = [enc(a,b) for a,b in zip(p,(0,)*(r+1)+h)]
                x,y = map(negative,pair)
                # Independent full-length, indexed Boolean recurrence.
                R = [{0}]+[set() for _ in range(20)]
                for g in [v for a in labels for v in [a]*3]+[x,y]:
                    for j in range(20,0,-1):
                        R[j].update((((s^g)^(((s&g)&341)<<1)) for s in R[j-1]))
                assert 0 not in R[4] and 0 not in R[20]
                example[key] = (labels,x,y)
    assert H['parents']==expected
    print("rank, normalized parents:",r,H['parents'])
    print("parent counts by (one-packet possible, two of one possible, one each of two possible):",
          sorted((k,v) for k,v in H.items() if isinstance(k,tuple)))
    print("ordered one-type label assignments, capacity 1 / 2:",
          H['single label assignments'],H['double label assignments'],
          "per-parent extrema:",bounds)
    print("residual packet examples, base-four coordinate encoding:",example,flush=True)
```
