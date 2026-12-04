```python
from functools import cache
from fractions import Fraction
from itertools import combinations
import sympy as sp

S = ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
T = ((2,6),) + S[1:]
F = ((1,5),(1,7),(1,8),(2,4),(2,5),(5,7))

def crosses(e, f):
    i,j = e
    u,v = f
    return i < u < j < v or u < i < v < j

for tri in (S, T, F):
    assert len(set(tri)) == 6 and not any(crosses(e,f) for e,f in combinations(tri,2))

def ptolemy(tri):
    @cache
    def p(e):
        i,j = e
        if j-i in (1,8):
            return {(0,)*6: 1}
        if e in tri:
            return {tuple(int(d == tri.index(e)) for d in range(6)): 1}
        u,v = next(f for f in tri if crosses(e,f))
        d = tri.index((u,v))
        out = {}
        for h,g in ((u,v),(v,u)):
            for s,A in p(tuple(sorted((i,h)))).items():
                for t,B in p(tuple(sorted((j,g)))).items():
                    w = tuple(s[n]+t[n]-int(n == d) for n in range(6))
                    out[w] = out.get(w,0) + A*B
        return out
    return p

old, direct = ptolemy(S), ptolemy(T)
b,c,x,y,z = gens = sp.symbols("b c x y z")
exchange = sp.Poly(b*x+c, *gens, domain=sp.ZZ)

def flip_factor(e):
    layers = {}
    for (r,*w),A in old(e).items():
        layers.setdefault(r,{})[tuple(w)] = A
    out = {}
    for r,L in layers.items():
        lo = tuple(map(min,zip(*L)))
        def shift(w, sign):
            return tuple(v + sign*h for v,h in zip(w,lo))
        P = sp.Poly.from_dict({shift(w,-1): A for w,A in L.items()}, gens, domain=sp.ZZ)
        K = P*exchange**r if r >= 0 else P.exquo(exchange**(-r))
        for w,A in K.terms():
            out[(-r,)+shift(w,1)] = int(A)
    assert out == direct(e) and min(out.values()) > 0
    return out

# Transforming each factor exactly and then convolving gives the complete K_r
# for H: the old a-exponents add, as do the powers of the exchange binomial.
factors = [flip_factor(e) for e in F]
maxpow = (1,8,3,1,2,12)
for d in range(6):
    assert sum(m*max(abs(w[d]) for w in P) for m,P in zip(maxpow,factors)) + 2 < 128

def pack(w):
    return sum(v << (8*j) for j,v in enumerate(w))

bias = pack((128,)*6)
def unpack(s):
    return tuple((((s+bias) >> (8*j)) & 255)-128 for j in range(6))

terms = [[(pack(w),A) for w,A in P.items()] for P in factors]
mass = [sum(P.values()) for P in factors]

def times(P, i):
    out = {}
    for h,A in terms[i]:
        if A == 1:
            for w,B in P.items():
                u = w+h
                out[u] = out.get(u,0)+B
        else:
            for w,B in P.items():
                u = w+h
                out[u] = out.get(u,0)+A*B
    return out

def scan(P,k,l):
    powers = (1,2*k,3,1,2,3*l)
    assert sum(P.values()) == sp.prod(a**m for a,m in zip(mass,powers))
    count = ties = bad = holes = 0
    num = den = witness = None
    for s,L in P.items():
        R = P.get(s+2,0)
        if not R:
            continue
        M = P.get(s+1,0)
        n,d = M*M,L*R
        count += 1
        holes += M == 0
        ties += n == d
        bad += n < d
        if den is None or n*den < num*d:
            num,den,witness = n,d,(unpack(s+1),(L,M,R))
    print((k,l), len(P), count, holes, ties, bad,
          Fraction(num,den) if den is not None else None, witness, flush=True)

base = {0:1}
for i in (0,2,2,2,3,4,4):
    base = times(base,i)

print("seed order: 26,36,06,02,35,68; factor values at ones:", mass)
print("(k,l) terms positive_endpoint_triples missing_midpoints ties failures min_ratio (center,(L,M,R))", flush=True)
K = base
last_k = 0
for k in (1,2,4):
    for _ in range(2*(k-last_k)):
        K = times(K,1)
    last_k = k
    P = K
    last_l = 0
    for l in (1,2,4):
        for _ in range(3*(l-last_l)):
            P = times(P,5)
        last_l = l
        scan(P,k,l)
    del P
```
