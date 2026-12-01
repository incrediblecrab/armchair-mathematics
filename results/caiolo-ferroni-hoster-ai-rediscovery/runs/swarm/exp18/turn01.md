```python
from itertools import product
from math import comb, prod
from fractions import Fraction

def gamma(a, b, c):
    n = (a, b, c)
    def rank(i, j, k):
        return min(6, min(4, min(2, i) + j) + k)
    flats = []
    for u in product(range(a+1), range(b+1), range(c+1)):
        r = rank(*u)
        if not 0 < r < 6:
            continue
        if all(u[t] == n[t] or rank(*(v + (s == t) for s,v in enumerate(u))) > r
               for t in range(3)):
            flats.append((r,u))
    f = [1] + [0]*31
    previous = []
    for r,u in sorted(flats):
        bit = 1 << (r-1)
        chains = {bit: 1}
        for q,v,lower in previous:
            if q >= r or any(x > y for x,y in zip(v,u)):
                continue
            multiplicity = prod(comb(y,x) for x,y in zip(v,u))
            for mask, count in lower.items():
                m = bit | mask
                chains[m] = chains.get(m, 0) + multiplicity*count
        previous.append((r,u,chains))
        multiplicity = prod(comb(y,x) for x,y in zip(u,n))
        for m,count in chains.items():
            f[m] += multiplicity*count
    h = f[:]
    for j in range(5):
        for m in range(32):
            if m & (1<<j):
                h[m] -= h[m ^ (1<<j)]
    assert min(h) >= 0
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if not (s & (s<<1)) and s.bit_count() == j) for j in range(3))

base = (4,3,3)
def indices(degrees):
    return product(*(range(d+1) for d in degrees))

def differences(values, deg):
    result = {}
    for I in indices(deg):
        result[I] = sum((-1)**(sum(I)-sum(J))*prod(comb(i,j) for i,j in zip(I,J))*values[J]
                        for J in indices(I))
    return result

deg = (1,3,5)
grid = {I: gamma(*(n+i for n,i in zip(base,I))) for I in indices(deg)}
cols = [differences({I:g[t] for I,g in grid.items()},deg) for t in range(3)]
rows = {I:tuple(col[I] for col in cols) for I in grid if any(col[I] for col in cols)}
def evaluate(a,b,c):
    terms = [(prod(comb(n,k) for n,k in zip((a-4,b-3,c-3),I)),v) for I,v in rows.items()]
    return tuple(sum(w*v[t] for w,v in terms) for t in range(3))

def disc(g):
    p,q,r = g
    return q*q - 4*p*r

for n in [(14,3,3),(4,13,3),(4,3,13),(6,7,8),(9,14,6)]:
    g = gamma(*n)
    assert evaluate(*n) == g
    p,q,r = g
    h0,h1,h2 = p,5*p+q,10*p+3*q+r
    print("sizes",n,"gamma",g,"H ascending",(h0,h1,h2,h2,h1,h0),"D",disc(g))

print("nonzero Newton rows (indices, gamma triple):")
for row in rows.items():
    print(*row)
if all(v[0]>0 for v in rows.values()):
    for j in (1,2):
        quot = [Fraction(v[j],v[0]) for v in rows.values()]
        print("gamma[%d]/gamma[0] coefficient ratio range"%j,min(quot),max(quot))

separators = [d for d in range(1,80) if all(d*q-r-d*d*p > 0 for p,q,r in rows.values())]
print("strict integer separators (-1/d):",separators)
if separators:
    d = 8 if 8 in separators else separators[len(separators)//2]
    margins = [d*q-r-d*d*p for p,q,r in rows.values()]
    print("d",d,"Newton margin min/max",min(margins),max(margins),
          "constant",d*grid[0,0,0][1]-grid[0,0,0][2]-d*d*grid[0,0,0][0])

dd = (2,6,10)
D = differences({I:disc(evaluate(*(n+i for n,i in zip(base,I)))) for I in indices(dd)},dd)
nz = [v for v in D.values() if v]
print("D Newton certificate: negative/positive/zero",
      sum(v<0 for v in nz),sum(v>0 for v in nz),len(D)-len(nz),
      "constant",D[0,0,0],"smallest nonzero",min(nz))
```
