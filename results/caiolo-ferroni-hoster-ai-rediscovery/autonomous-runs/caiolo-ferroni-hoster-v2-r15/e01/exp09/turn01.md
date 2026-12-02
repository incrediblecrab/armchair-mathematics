```python
from math import comb
from fractions import Fraction
from itertools import product

def gamma(a, b, p, q):
    levels = [[(c, i, r-c-i)
               for c in (0, 1)
               for i in range(min(a, r-c)+1)
               if 0 <= r-c-i <= b] for r in range(7)]
    def extensions(u, v):
        c, i, j = u
        d, s, t = v
        if d < c or s < i or t < j:
            return 0
        z = comb(a-i, s-i)*comb(b-j, t-j)
        return z*p**(s-i)*q**(t-j) if d == 0 else z
    trans = {(r,s): [[extensions(u,v) for u in levels[r]] for v in levels[s]]
             for s in range(1,7) for r in range(s)}
    end = [[1]]
    f = [1]
    for mask in range(1,64):
        s = mask.bit_length()
        prev = mask ^ (1 << (s-1))
        v = end[prev]
        end.append([sum(x*y for x,y in zip(row,v))
                    for row in trans[prev.bit_length(),s]])
        f.append(sum(end[-1]))
    beta = f[:]
    for i in range(6):
        for m in range(64):
            if m & (1 << i):
                beta[m] -= beta[m ^ (1 << i)]
    g = [0]*4
    for m in range(32):
        if not (m & (m << 1)):
            g[m.bit_count()] += beta[63 ^ m]
    return tuple(g)

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def ev(g, t):
    u,v = t.numerator,t.denominator
    return sum(c*u**i*v**(3-i) for i,c in enumerate(g))

# Each proper flag uses at most six lines and chooses a point only on
# lines in its last tip-free flat. Thus gamma is symmetric multiaffine
# in the individual line sizes. Expand around line size 2.
# G(n,h) uses h sizes 3 and n-h sizes 2; Delta_h^k extracts the
# coefficient of a specified k-line monomial. It has degree <=6-k in n.
G = {(n,h): gamma(n-h,h,2,3) for n in range(7,14) for h in range(7)}
K = {}
for k in range(7):
    for j in range(7-k):
        K[k,j] = tuple(
            sum((-1)**(j-s+k-h)*comb(j,s)*comb(k,h)*G[7+s,h][i]
                for s in range(j+1) for h in range(k+1))
            for i in range(4))

def expanded(a,b,p,q):
    e = [sum(comb(a,k-i)*comb(b,i)*(p-2)**(k-i)*(q-2)**i
             for i in range(k+1) if k-i <= a and i <= b) for k in range(7)]
    return tuple(sum(e[k]*comb(a+b-7,j)*w[i] for (k,j),w in K.items())
                 for i in range(4))

samples = [(6,1,2,3),(1,6,2,1000),(6,1,2,10**9),
           (1000,1,2,10**6),(1,1000,2,10**6),(17,31,37,101)]
for args in samples:
    g = gamma(*args)
    assert g == expanded(*args)
    print("sample",args,"gamma",g,"discriminant",disc(g))

print("basis cubics",len(K),"coefficient minima",
      tuple(min(w[i] for w in K.values()) for i in range(4)))
# Look for two rational arguments with alternating signs shared by all
# basis cubics, which would settle the full parameter family.
grid = sorted({Fraction(-u,v) for u in range(1,41) for v in range(1,101)},
              key=lambda r:(abs(r.numerator)+r.denominator,r.denominator))
pos = [t for t in grid if all(ev(w,t)>0 for w in K.values())]
neg = [t for t in grid if all(ev(w,t)<0 for w in K.values())]
pair = next(((s,t) for s in pos for t in neg if s<t),None)
print("common sign probes",pair)
if pair:
    s,t = pair
    print("minima: leading, cleared value at s, negated cleared value at t, constant",
          tuple(min(col) for col in zip(*[(w[3],ev(w,s),-ev(w,t),w[0])
                                          for w in K.values()])))
else:
    for key,w in K.items():
        print(key,w,"discriminant",disc(w))

counts = [1,2,3,4,5,6,7,10,20,100,10**3,10**6]
sizes = [2,3,4,7,20,100,10**3,10**6,10**12]
tested = 0
for a,b in product(counts,repeat=2):
    if a+b < 7:
        continue
    for p,q in product(sizes,repeat=2):
        if p >= q:
            continue
        g = expanded(a,b,p,q)
        D = disc(g)
        tested += 1
        if D <= 0:
            assert g == gamma(a,b,p,q)
            print("nonpositive discriminant",(a,b,p,q),g,D)
            if D < 0:
                raise SystemExit
print("grid completed",tested)
```
