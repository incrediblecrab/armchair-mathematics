```python
from math import prod
from fractions import Fraction
from functools import lru_cache
import sympy as sp

# Polynomials in z, low coefficient first; Y=q^max(7,c)*(1+z).
def mul(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return v

def disc(g):
    a, b, c, d = g  # constant first
    bb, cc, ad = mul(b,b), mul(c,c), mul(a,d)
    terms = [mul(bb,cc), mul(mul(a,c),cc), mul(mul(b,d),bb),
             mul(ad,ad), mul(mul(b,c),ad)]
    return [sum(k*v for k,v in zip((1,-4,-4,-27,18), col))
            for col in zip(*terms)]

stable = [s for s in range(32) if not (s & (s << 1))]

@lru_cache(None)
def weights(q):
    den = {(i,j): prod(q**j-q**h for h in range(i,j))
           for j in range(1,7) for i in range(j)}
    D = den[0,6]
    w = {}
    for mask in range(64):
        ranks = [i+1 for i in range(6) if mask >> i & 1]
        j,l = (ranks[0],ranks[-1]) if ranks else (0,0)
        divisor = prod(den[i,k] for i,k in zip([0]+ranks,ranks))
        scale, rem = divmod(D, divisor)
        assert rem == 0
        row = w.setdefault((j,l), [0]*4)
        for s in stable:
            t = 63 ^ s  # Theorem 4.9: beta([6] \ s)
            if mask & t == mask:
                row[s.bit_count()] += (-1)**(t.bit_count()-mask.bit_count())*scale
    return D, w

def gamma(q, c):
    m = max(7,c)
    B, A = q**m, q**(m-c)
    D, w = weights(q)
    def factors(b,i,j):
        p = [1]
        for h in range(i,j):
            p = mul(p, [b-q**h,b])
        return p
    g = [[0]*7 for _ in range(4)]
    for (j,l), row in w.items():
        f = [1] if j == 0 else mul(
            [x-y for x,y in zip(factors(B,0,j), factors(A,0,j))],
            factors(B,j,l))
        for k in range(4):
            for i,v in enumerate(f):
                g[k][i] += row[k]*v
    return D,g

def direct(q,n,c):  # independent integer flag enumeration, no polynomial scaling
    def gb(a,b):
        if b>a:
            return 0
        return prod(q**a-q**i for i in range(b)) // prod(q**b-q**i for i in range(b))
    h = [1]
    for mask in range(1,64):
        r = [j+1 for j in range(6) if mask>>j & 1]
        h.append((gb(n,r[0])-gb(n-c,r[0])) *
                 prod(gb(n-i,j-i) for i,j in zip(r,r[1:])))
    for i in range(6):
        for mask in range(64):
            if mask>>i & 1:
                h[mask] -= h[mask^(1<<i)]
    return [sum(h[63^s] for s in stable if s.bit_count()==k) for k in range(4)]

qs = [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,31,32,49,64,81,121,128]
cs = [*range(2,17),20,32]
probes = list(map(Fraction, "1/16 1/10 1/8 1/6 1/5 1/4 1/3 2/5 1/2 2/3 3/4 1 3/2 2 3 4 5 6 8 10".split()))
common = {sg:set(probes) for sg in (-1,1)}
unclear = []
degrees = set()
z = sp.Symbol("z")
for q in qs:
    for c in cs:
        D,g = gamma(q,c)
        if c in (2,7,16):
            for n in (max(7,c),max(7,c)+2):
                at = q**(n-max(7,c))-1
                assert [sum(v*at**i for i,v in enumerate(p)) for p in g] == [
                    D*x for x in direct(q,n,c)]
        delta = disc(g)
        degrees.add(max(i for i,v in enumerate(delta) if v))
        if not (delta[0]>0 and min(delta)>=0):
            unclear.append((q,c))
        for sg in (-1,1):
            for t in tuple(common[sg]):
                b, a = t.denominator, -q*t.numerator
                v = [sg*sum(a**k*b**(3-k)*g[k][i] for k in range(4)) for i in range(7)]
                if v[0]<=0 or min(v)<0:
                    common[sg].remove(t)
        if (q,c) in ((2,2),(2,7),(3,2)):
            g0 = [p[0]//D for p in g]
            print("seed q,c,n =",q,c,max(7,c),"gamma =",g0,
                  "discriminant =",delta[0]//D**4)
print("fixed (q,c) pairs:",len(qs)*len(cs),"degrees:",sorted(degrees),
      "strictly positive by shifted coefficients:",len(qs)*len(cs)-len(unclear))
print("exceptions:",unclear[:25],"total",len(unclear))
print("common probes t for sign of gamma(-q*t), certified for z>=0:",
      {sg:list(map(str,sorted(v))) for sg,v in common.items()})

# If a shifted coefficient test failed, isolate roots exactly on the admissible ray.
for q,c in unclear[:8]:
    D,g = gamma(q,c)
    P = sp.Poly.from_list(list(reversed(disc(g))),z,domain=sp.ZZ).primitive()[1]
    intervals = P.intervals(inf=0,eps=sp.Rational(1,8))
    print("q,c =",q,c,"nonnegative z root isolators with multiplicities:",intervals)
    bound = max([b for ((a,b),mult) in intervals]+[0])+1
    n = max(7,c)
    while True:
        at = q**(n-max(7,c))-1
        if P.eval(at)<0:
            print("COUNTEREXAMPLE q,n,w =",q,n,n-c,"gamma =",direct(q,n,c))
            break
        if at>bound:
            break
        n += 1
```
