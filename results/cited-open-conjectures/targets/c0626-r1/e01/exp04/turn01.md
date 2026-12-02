```python
from itertools import product
from functools import lru_cache
from math import comb

def search(q):
    n = 2*q
    L = (3*q-1, 3*q)
    bits = 6*q+2
    mask = (1 << bits)-1
    stride = L[0]+1
    X, Y = 1 << bits, 1 << (stride*bits)
    types = list(product(range(3), repeat=4))

    def parity(a,b):
        p = [0,0]
        for i in range(a+1):
            for j in range(b+1):
                p[(i+j)%2] += (comb(a,i)*comb(b,j)) << (bits*(i+stride*j))
        return p

    def mul(m,p):
        a,b,c,d = m
        e,f,g,h = p
        return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

    @lru_cache(None)
    def arc(t,h):
        if h == 0:
            return (1,0,0,1)
        if h == 1:
            a,b = parity(*t[:2])
            c,d = parity(*t[2:])
            return (a*c,b*d,b*c,a*d)
        left = arc(t,h//2)
        return mul(left,arc(t,h-h//2))

    @lru_cache(None)
    def filler(f,g):
        return pow(1+X,f)*pow(1+Y,g)

    def usage(t):
        return (t[0]+t[2],t[1]+t[3])

    tested = zeros = ties = 0
    best = None
    samples = []
    for h in range(1,q+1):
        for u in types:
            ux,uy = usage(u)
            for v in types:
                if h == q and u > v:
                    continue
                vx,vy = usage(v)
                f = L[0]-h*ux-(n-h)*vx
                g = L[1]-h*uy-(n-h)*vy
                if min(f,g) < 0:
                    continue
                a,b,c,d = arc(u,h)
                e,j,k,l = arc(v,n-h)
                # trace of the product, with nonnegative indexed coefficients.
                F = (a*e+b*k+c*j+d*l)*filler(f,g)
                counts = tuple((F >> (bits*((3-i)*q+stride*i*q))) & mask
                               for i in (1,2,3))
                s = sum(counts)
                tested += 1
                zeros += (s == 0)
                if best is None or s < best:
                    best, ties, samples = s, 0, []
                if s == best:
                    ties += 1
                    if len(samples) < 4:
                        samples.append((h,u,v,(f,g),counts))
    t = (1,1,0,0)
    a,b,c,d = arc(t,n)
    base = (a+d)*filler(q-1,q)
    base_counts = tuple((base >> (bits*((3-i)*q+stride*i*q))) & mask
                        for i in (1,2,3))
    assert base_counts == (0,comb(2*q,q),0)
    print("q, tested, zeros, minimum, ties:",q,tested,zeros,best,ties,
          "\nminimizers (h,u,v,fillers,counts):",samples,
          "\nbasis extension:",base_counts,flush=True)
    arc.cache_clear()
    filler.cache_clear()

for q in (4,8):
    search(q)
```
