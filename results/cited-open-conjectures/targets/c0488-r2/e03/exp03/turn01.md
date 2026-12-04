```python
from itertools import product
from collections import Counter

# F4 = F2[w]/(w^2+w+1), with 0,1,w,w+1 encoded as 0,1,2,3.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
def power(a, e):
    return 1 if e == 0 else (0 if a == 0 else (1,a,M[a][a])[e % 3])

def exps(d, k):
    if k == 1:
        yield (d,)
    else:
        for i in range(d, -1, -1):
            for tail in exps(d-i, k-1):
                yield (i,) + tail

def row(p, mons):
    v = 0
    for j, mon in enumerate(mons):
        a = 1
        for x,e in zip(p, mon):
            a = M[a][power(x,e)]
        v |= a << (2*j)
    return v

def insert(B, v):
    while v:
        j = (v.bit_length()-1)//2
        a = v >> (2*j)
        if B[j] is not None:
            v ^= B[j][a]
        else:
            lo, hi = v & 0x55555555555555555555555555555555, (v >> 1) & 0x55555555555555555555555555555555
            wv = hi | ((lo ^ hi) << 1)
            multiples = (0,v,wv,v^wv)
            # Entry c cancels leading coefficient c, regardless of pivot scale.
            B[j] = tuple(multiples[M[c][power(a,2)]] for c in range(4))
            return 1
    return 0

def rank(points, d):
    if not points:
        return 0
    mons = list(exps(d,len(points[0])))
    B = [None]*len(mons)
    return sum(insert(B,row(p,mons)) for p in points)

plane = [p for p in product(range(4), repeat=3) if any(p) and next(x for x in p if x) == 1]
fixed = [p for p in plane if sum(x != 0 for x in p)%2 == 0]
free = [p for p in plane if p not in fixed]
assert (len(fixed),len(free)) == (9,12)

# Modulo S, quartics have unique representatives A4 + x0*A3 + x0^2*A2.
# The 3-by-3 Vandermonde change of rows on each full fiber extracts all
# three coefficients; on fixed fibers only A4 is evaluated.
rows = {d: [row(p,list(exps(d,3))) for p in free+fixed] for d in (2,3,4)}
omega = [a for a in exps(5,4) if 5 not in a[1:3]]
H = {r: 25*a[0]+5*a[1]+a[2] for r,a in enumerate(omega,3)}
assert len(H) == 54 and H[24] == 41

hist = [Counter() for _ in range(46)]
hits = Counter()
samples = {}
def record_fixed(i, mask, B, k, n, h, fm):
    hist[n][h] += 1
    r = 12+n-h
    if 75-n > H[r]:
        hits[n,h] += 1
        samples.setdefault((n,h),(fm,mask))
    for j in range(i,9):
        C = B.copy()
        inc = insert(C,rows[4][12+j])
        record_fixed(j+1, mask | (1<<j), C, k+1, n+1, h+inc, fm)

for fm in range(4096):
    inds = [j for j in range(12) if fm >> j & 1]
    h = 0
    for d in (2,3,4):
        B = [None]*len(list(exps(d,3)))
        h += sum(insert(B,rows[d][j]) for j in inds)
    if fm in (0,1,37,341,1023,4095):
        chosen = fixed[::2]
        actual = [(0,)+p for p in chosen] + [(x,)+free[j] for j in inds for x in (1,2,3)]
        C = B.copy()
        check = h + sum(insert(C,rows[4][12+j]) for j in range(0,9,2))
        assert check == rank(actual,4)
    record_fixed(0,0,B,0,3*len(inds),h,fm)

assert sum(sum(hh.values()) for hh in hist) == 2**21
print("n=33: rank -> number of unions", sorted(hist[33].items()))
print("n=33 total",sum(hist[33].values()),"rank <=21",sum(v for h,v in hist[33].items() if h<=21))
print("all sizes: n, minimum rank, r at minimum, best residual excess")
for n,hh in enumerate(hist):
    h = min(hh)
    r = 12+n-h
    print(n,h,r,75-n-H[r])
print("strict hits (n,h): count, first (free mask,fixed mask)")
for key in sorted(hits):
    print(key,hits[key],samples[key])
print("free and fixed projection representatives in mask-bit order:",free,fixed)
```
