```python
from math import comb
from itertools import accumulate
from functools import cache

ranks = (6, 7, 20, 24, 32, 48, 64)
R = max(ranks)
excesses = (0, 1, 64)
B = R + max(excesses)

def triangle(m):
    # Entry (b,j) counts full-mark flats with b-j free blocks.
    rows = [[1]]
    for b in range(1, B+1):
        old = rows[-1]
        rows.append([1] + [(old[j] if j < len(old) else 0)
                           + (1 + m*(b-j))*old[j-1]
                           for j in range(1, min(b,R-1)+1)])
    return rows

S = [[1]]
for b in range(1, B+1):
    old = S[-1]
    S.append([1] + [(old[j] if j < len(old) else 0) + (b-j)*old[j-1]
                    for j in range(1, min(b,R-1)+1)])

def togamma(H):
    D = len(H)-1
    assert H == H[::-1]
    g = []
    for i in range(D//2+1):
        g.append(H[i]-sum(c*comb(D-2*h,i-h) for h,c in enumerate(g)))
    return tuple(g)

def compute(q, m, T):
    # Directly from the incidence definitions:
    # (Z_{-1}-x Z_{-x}) H* = (1-x) Z_{-x}, Z_y(s,t)=y^rank(s,t).
    # In a rank-d upper interval the top and RHS combine to (-1)^(d+1)[d]_x.
    # Multiplication by [j+1]_x on each proper jump is a range addition.
    full, loss, answers = [None], [None], {}
    pw = [m**j for j in range(R)]
    for d in range(1,R+1):
        b = d+q
        f, l = [(-1)**(d+1)]+[0]*d, [0]*(d+1)
        for j in range(1,d):
            sign = (-1)**(j+1)
            t = sign*T[b][j]
            a = sign*S[b-1][j-1]*pw[j-1]
            u = sign*S[b-1][j]*pw[j]
            for i,(y,z) in enumerate(zip(full[d-j],loss[d-j])):
                v, w = t*y, a*y+u*z
                f[i] += v
                f[i+j+1] -= v
                l[i] += w
                l[i+j+1] -= w
        F, L = list(accumulate(f[:-1])), list(accumulate(l[:-1]))
        full.append(F)
        loss.append(L)
        if d in ranks:
            answers[d] = togamma([y-b*z for y,z in zip(F,L)]), togamma(F)
    return answers

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(v,v[1:])]
    return out

values = {}
for m in (*range(2,R+2),257):
    T = triangle(m)
    for q in excesses:
        for r,v in compute(q,m,T).items():
            values[q,r,m] = v

def at_k(pair,n,k):
    lo,hi = pair
    nums = [k*b+(n-k)*a for a,b in zip(lo,hi)]
    assert all(v%n == 0 for v in nums)
    return tuple(v//n for v in nums)

assert at_k(values[0,6,3],6,1) == (40040,455696,439178)
assert at_k(values[1,7,2],8,7) == (1942143,51491797,132176324,24768135)

def sign_at(p,a,h):
    # Sign at -a/2^h, integer Horner evaluation.
    v = p[-1]
    for i,c in enumerate(reversed(p[:-1]),1):
        v = (c << (i*h)) - a*v
    return (v>0)-(v<0)

@cache
def grid(r):
    nodes = []
    for e in range(-2*r-4,10):
        for mantissa in range(32,64):
            a,h = mantissa,5-e
            if h<0:
                a,h = a << (-h),0
            while h and not (a&1):
                a,h = a//2,h-1
            nodes.append((a,h))
    return nodes

def common_bands(ps,r):
    ps = list(dict.fromkeys(p for p in ps if any(p)))
    ref = ps[0]
    d = len(ref)-1
    assert all(len(p)==d+1 for p in ps)
    if not all(p[0]>0 and p[-1]>0 for p in ps):
        return 0
    bands = [[]]
    for a,h in grid(r):
        s = sign_at(ref,a,h)
        if s:
            if s != (-1)**(len(bands)-1):
                bands.append([])
            bands[-1].append((a,h))
    if len(bands)!=d+1:
        return -1
    found = 1  # 0 and -infinity are already certified
    for i,band in enumerate(bands[1:-1],1):
        s = (-1)**i
        for a,h in sorted(band,key=lambda z:abs(band.index(z)-len(band)//2)):
            if all(sign_at(p,a,h)==s for p in ps[1:]):
                found += 1
                break
    return found

for r in ranks:
    for q in excesses:
        tables = [differences([values[q,r,m][k] for m in range(2,r+2)])
                  for k in (0,1)]
        for k,T in enumerate(tables):
            assert values[q,r,257][k] == tuple(sum(comb(255,j)*p[i] for j,p in enumerate(T))
                                               for i in range(len(T[0])))
        ps = [T[0] for T in tables]+[T[-1] for T in tables]+[p for T in tables for p in T]
        d = (r-1)//2
        found = common_bands(ps,r)
        print("r,n =",r,r+q,"common all-m separator test",found,"of",d,flush=True)
        if found != d:
            samples = (2,3,8,32,65,257)
            print("  fixed-m tests (m, certified):",
                  [(m,common_bands(values[q,r,m],r)) for m in samples],flush=True)
```
