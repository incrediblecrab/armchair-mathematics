```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from fractions import Fraction

edges = list(combinations(range(1, 6), 2))
U = sum(1 << edges.index(e) for e in ((1, 3), (2, 3)))
V = sum(1 << edges.index(e) for e in ((1, 4), (2, 4)))
top = 1023
other = top ^ (U | V)
gr = []
for s in range(top + 1):
    blocks = [{i} for i in range(1, 6)]
    for j, (a, b) in enumerate(edges):
        if s & (1 << j):
            A = next(C for C in blocks if a in C)
            B = next(C for C in blocks if b in C)
            if A != B:
                blocks.remove(B)
                A.update(B)
    gr.append(5 - len(blocks))
fs = [f for f in range(top+1) if all(gr[f | (1 << j)] > gr[f]
      for j in range(10) if not f & (1 << j))]
assert len(fs) == 52
below = {f: [h for h in fs if h != f and h & f == h] for f in fs}
profiles = {}
for f in fs:
    profiles[f] = Counter((gr[s], (s & U).bit_count(), (s & V).bit_count(),
                           (s & other).bit_count()) for s in range(f+1) if s & f == s)

# Propositions 4.6 and 4.7, separately from the flag h-vector computation.
def augmented(n, sums):
    out = [0]*(n+1)
    for i, poly in enumerate(sums):
        sign = -(-1)**(n-i)
        for j, a in enumerate(poly):
            for h in range(n-i+1):
                out[j+h] += sign*a
    return out

boolean = [[1]]
for n in range(1, 8):
    boolean.append(augmented(n, [[comb(n,i)*x for x in boolean[i]] for i in range(n)]))

@cache
def calc(k, u, v):
    if u > v:
        return calc(k, v, u)
    d = k + 3
    @cache
    def support(a, b, c):
        terms = [(p*u+q*v, (-1)**(a+b-p-q)*comb(a,p)*comb(b,q))
                 for p in range(a+1) for q in range(b+1)]
        return [sum(w*comb(n, i-c) for n,w in terms) if i >= c else 0
                for i in range(d+1)]
    aug = {}
    for f in fs:
        size = f.bit_count() + (u-1)*(f & U).bit_count() + (v-1)*(f & V).bit_count()
        n = k + gr[f]
        if size < n:
            continue
        low = [0]*n
        for (r, a, b, c), mult in profiles[f].items():
            counts = support(a,b,c)
            for i in range(a+b+c, k+r):
                low[i] += mult*counts[i]
        sums = [[m*x for x in boolean[i]] for i,m in enumerate(low)]
        for h in below[f]:
            if h in aug:
                i = k+gr[h]
                sums[i] = [a+b for a,b in zip(sums[i],aug[h], strict=True)]
        aug[f] = augmented(n, sums)
    H = aug[top][:]
    for i, poly in enumerate(sums):
        for j, a in enumerate(poly):
            H[n-i+j] += (-1)**(n-i)*a
    assert H[-1] == 0 and H[:-1] == H[-2::-1]
    rem = H[:-1]
    g = []
    for i in range(d//2+1):
        a = rem[i]
        g.append(a)
        for j in range(d-2*i+1):
            rem[i+j] -= a*comb(d-2*i,j)
    assert not any(rem)
    return tuple(g), tuple(H[:-1])

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*d*b**3-4*a*c**3-27*a*a*d*d+18*a*b*c*d

def indices(k,A,B,D):
    for i in range((D if A == k+1 else 0)+1):
        for j in range((D-i if B == k+1 else 0)+1):
            yield i,j

def newton(k,A,B,D,fn):
    ij = list(indices(k,A,B,D))
    vals = {(i,j):fn(A+i,B+j) for i,j in ij}
    return {(i,j):sum((-1)**(i+j-x-y)*comb(i,x)*comb(j,y)*vals[x,y]
                      for x in range(i+1) for y in range(j+1)) for i,j in ij}

def check_scalar(k,D,fn):
    minima, consts, zeros, nonzero = [], [], [], 0
    for A,B in product(range(1,k+2), repeat=2):
        tab = newton(k,A,B,D,fn)
        minima.append(min(tab.values()))
        consts.append(tab[0,0])
        if tab[0,0] == 0:
            zeros.append((A,B))
        nonzero += sum(v != 0 for v in tab.values())
    return min(minima), min(consts), zeros, nonzero

checkpoint = {2:(406,13481,25566),3:(446,34871,167680,50640),
              4:(328,57601,585003,624820)}
for k in (2,3,4):
    g,H = calc(k,1,2)
    assert g == checkpoint[k]
    print("k, independent H* at (1,2), ascending:", k,H,flush=True)
    D0 = disc(calc(k,1,1)[0])
    checked = check_scalar(k,(2 if k==2 else 4)*(k+3),
                           lambda u,v:disc(calc(k,u,v)[0])-D0)
    print("D(1,1), Newton check of D-D(1,1) (min, min constant, zero origins, #nonzero):",
          D0, checked,flush=True)
    if k == 2:
        gs = [calc(k,1,k+1+j)[0] for j in range(k+4)]
        diffs = []
        while gs:
            diffs.append(gs[0])
            gs = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(gs,gs[1:])]
        l = max(i for i,row in enumerate(diffs) if any(row))
        a,b,c = diffs[l]
        rho = Fraction(b*b,4*a*c)
        print("k=2 strip u=1: top Newton degree, vector, limiting b^2/(4ac):",
              l,(a,b,c),rho)
        def excess(u,v):
            a,b,c = calc(2,u,v)[0]
            return rho.denominator*b*b - 4*rho.numerator*a*c
        print("Newton check of denominator-cleared excess over limit:",
              check_scalar(2,10,excess),flush=True)
```
