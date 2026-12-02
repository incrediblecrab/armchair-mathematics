```python
from functools import cache, reduce
from math import comb, gcd, log, asinh, sqrt
from collections import Counter
import numpy as np

def calculator(n, q, r):
    Q = [[1]]
    for m in range(1, n + 1):
        Q.append([1] + [Q[m-1][i-1] + q**i * Q[m-1][i]
                        for i in range(1, m)] + [1])

    # H*(W,top), where dim W=k, max pivot of W=j, and mask retains
    # only layers strictly above j. The bottom has k=j=0.
    @cache
    def H(k, j, mask):
        d = r - k
        out = [(-1)**(d + 1)] * d  # C(W,top)-D(W,top)
        for l in range(1, d):
            b = [0] * (d - l)
            if l <= j - k:
                v = Q[j-k][l]
                for i, a in enumerate(H(k+l, j, mask)):
                    b[i] += v*a
            bits = mask & ~((1 << (k+l-1)) - 1)
            while bits:
                bit = bits & -bits
                bits -= bit
                h = bit.bit_length()
                # Extensions of W with max pivot h>j: count lines of
                # echelon types in V_h/W not contained in V_(h-1)/W.
                v = q**(h-k-l) * Q[h-k-1][l-1]
                for i, a in enumerate(H(k+l, h, bits)):
                    b[i] += v*a
            sign = (-1)**(l+1)
            running = 0
            for i in range(d):
                if i < len(b):
                    running += b[i]
                if i > l and i-l-1 < len(b):
                    running -= b[i-l-1]
                out[i] += sign*running
        return tuple(out)
    return H

def gamma(h):
    R = len(h)-1
    assert h == h[::-1]
    g = []
    for i in range(R//2+1):
        g.append(h[i] - sum(a*comb(R-2*j, i-j) for j,a in enumerate(g)))
    return tuple(g)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if a:
        c = reduce(gcd, a, 0)
        if c != 1:
            a = [v//c for v in a]
    return a

def variations(signs):
    s = [v > 0 for v in signs if v]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        while a and len(a) >= len(b):
            shift = len(a)-len(b)
            c, t = abs(b[-1]), a[-1] * (1 if b[-1] > 0 else -1)
            a = primitive([c*v - (t*b[i-shift] if i >= shift else 0)
                           for i,v in enumerate(a)])
        a,b = b,[-v for v in a]
    return (variations([s[-1]*(-1)**(len(s)-1) for s in seq]),
            variations([s[0] for s in seq]), len(seq[-1])-1)

def layers(mask):
    return tuple(i+1 for i in range(mask.bit_length()) if mask >> i & 1)

def runs(mask):
    return (mask & ~(mask << 1)).bit_count()

def gaps(g, r):
    y = sorted(-v.real for v in np.roots([c/g[0] for c in g[::-1]]))
    u = sorted(2*asinh(0.5/sqrt(v)) for v in y)
    return (min(log(b/a) for a,b in zip(y,y[1:])),
            min([u[0]*(1 if (r-1)%2 else 2)] + [b-a for a,b in zip(u,u[1:])]))

counts = Counter()
best = {}
failures = []
for n in range(5,11):
    for q in (2,3,5):
        for r in range(5,n+1):
            H = calculator(n,q,r)
            for mask in range(1 << (n-1), 1 << n):
                h = H(0,0,mask)
                g = gamma(h)
                if mask == (1 << n)-1 and r == n:
                    assert g[0] == q**comb(n,2)
                v,w,e = sturm(g)
                counts[r,v,w,e] += 1
                if e or v-w != (r-1)//2 or min(g) <= 0:
                    failures.append((n,q,layers(mask),r,h,g,(v,w,e)))
                    continue
                if n == 10:
                    gg,gx = gaps(g,r)
                    categories = ["all"] + (["separated"] if runs(mask)>=3 else [])
                    for category in categories:
                        for metric, score in (("gamma",gg),("H",gx)):
                            key = (category,metric,r==n)
                            item = (score,n,q,layers(mask),r,g,(v,w))
                            if key not in best or item < best[key]:
                                best[key] = item
            H.cache_clear()
    print("completed dimension", n, "cumulative cases", sum(counts.values()), flush=True)

print("counts (rank,V(-inf),V(0),gcd degree):", sorted(counts.items()))
print("exceptions:", len(failures), failures[:5])
for key,item in sorted(best.items()):
    print("closest",key,"(log gap,n,q,A,r,gamma,variations):",item)
```
