```python
from functools import cache
from sympy.polys.rings import ring
from sympy import ZZ

R, n, m = ring("n,m", ZZ)
def subs(z):
    s = z
    while True:
        yield s
        if not s:
            return
        s = (s-1) & z

@cache
def partitions(z):
    if not z:
        return ((),)
    h = z & -z
    return tuple((h+s,) + p for s in subs(z-h) for p in partitions(z-h-s))

def connected(b, a):
    h, l = b & 3, b & 60
    return (b.bit_count() == 1 or h == 1 or
            (h == 2 and a & l == l) or (h == 3 and bool(a & l)))

states = []
for z in range(64):
    for p in partitions(63-z):
        h = next((b for b in p if b & 2), 0)
        for a in subs(h & 60):
            if all(connected(b,a) for b in p):
                states.append((6-len(p),z,p,a))
states.sort()

@cache
def weight(i,j,h):
    return n**i * m**j * (n-m)**h

# Independently use flag counts and Theorem 4.9, with symbolic weights.
flags = []
for r,z,p,a in states:
    pieces = {s for b in p for s in subs(b)}
    f = [R.zero for _ in range(1 << max(0,r-1))]
    f[0] = R.one
    for (s,y,q,c), lower in zip(states,flags):
        if s == 0 or s == r or y & ~z:
            continue
        i = j = h = 0
        for b in q:
            if b & z == b:
                if b & 2:
                    i += bool(b & 1)
                    j += (b & c).bit_count()
                    h += (b & 60 & ~c).bit_count()
                else:
                    i += b.bit_count()-1
            elif b not in pieces or (b & 2 and c != (a & b)):
                break
        else:
            w = weight(i,j,h)
            mask = 1 << (s-1)
            for t, val in enumerate(lower):
                f[mask | t] += w * val
    flags.append(f)

beta = flags[-1].copy()
assert beta[1] == 6+4*(n+m)
for bit in (1,2,4,8,16):
    for t in range(32):
        if t & bit:
            beta[t] -= beta[t ^ bit]

A,B,C = (sum((beta[31 ^ t] for t in range(16)
               if t.bit_count()==i and not t & (t << 1)), R.zero)
         for i in range(3))
assert A == (1+n)*(1+n+m)**4-n*(1+n)**4
def value(P,N,M):
    return sum(int(c)*N**i*M**j for (i,j),c in P.items())
assert tuple(value(P,4,2) for P in (A,B,C)) == (9505,190876,269592)
print("gamma coefficient polynomials (row i is [n^i], ascending powers of m)")
def rows(P):
    return [[int(P.get((i,j),0)) for j in range(6-i)] for i in range(6)]
for name,P in zip("ABC",(A,B,C)):
    print(name,rows(P))

good = []
for d in range(1,33):
    Q = d*B-d*d*A-C
    if Q.get((0,0),0)>0 and min(Q.values())>=0:
        good.append(d)
print("coefficientwise separators without shifts:",good)
if good:
    d = good[0]
    Q = d*B-d*d*A-C
    print("d =",d,"Q rows =",rows(Q))
else:
    for d in (3,4,5,6):
        Q = d*B-d*d*A-C
        V = sum((c*(m+n)**i*m**j for (i,j),c in Q.items()),R.zero)
        print("d =",d,"Q(m+v,m), rows by power of v:",rows(V))
```
