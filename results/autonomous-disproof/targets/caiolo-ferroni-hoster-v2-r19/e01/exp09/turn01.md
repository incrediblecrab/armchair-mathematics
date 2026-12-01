```python
from functools import cache
from itertools import product
from math import comb

# A bit in position h-1 denotes a flat of rank h, for 1 <= h <= 5.
stable = [s for s in range(16) if not (s & (s << 1))]
weights = [[sum((-1)**((31 ^ s).bit_count() - m.bit_count())
                for s in stable if s.bit_count() == j and not (s & m))
            for j in range(3)] for m in range(32)]

types = sorted((u for u in product(range(6), repeat=3) if sum(u) <= 5),
               key=sum)

def evaluator(q, dmax):
    gauss = [[0]*6 for _ in range(dmax+1)]
    gauss[0][0] = 1
    for n in range(1, dmax+1):
        gauss[n][0] = 1
        for i in range(1, min(n, 5)+1):
            gauss[n][i] = gauss[n-1][i-1] + q**i * gauss[n-1][i]

    @cache
    def lifts(c, k, h):
        return gauss[c][k] * q**((c-k)*h)

    def number(v, u):
        a,b,c = v
        i,j,k = u
        if a<i or b<j or c<k:
            return 0
        return gauss[a][i] * gauss[b][j] * lifts(c,k,i+j)

    # flags[v][m]: flags strictly below a fixed flat v, of rank set m.
    flags = {}
    local = {}
    for v in types:
        r = sum(v)
        f = {0: 1}
        for u, fu in flags.items():
            h = sum(u)
            if not 0 < h < r:
                continue
            n = number(v,u)
            if n:
                bit = 1 << (h-1)
                for m, val in fu.items():
                    f[m | bit] = f.get(m | bit, 0) + n*val
        flags[v] = f
        bit = 1 << (r-1) if r else 0
        local[v] = tuple(sum(val * weights[m | bit][j] for m,val in f.items())
                         for j in range(3))

    def gamma(v):
        g = [0,0,0]
        for u,w in local.items():
            n = number(v,u)
            if n:
                for j in range(3):
                    g[j] += n*w[j]
        return tuple(g)
    return gamma

def disc(g):
    a,b,c = g
    return b*b - 4*a*c

D = 22
triples = [(a,b,d-a-b) for d in range(7,D+1)
           for a in range(1,d) for b in range(a,d-a)]
fields = (2,3,4,5,7,8,9,16,31,64,257)
ev = {q:evaluator(q,D) for q in fields}
for q in fields:
    best = None
    for v in triples:
        g = ev[q](v)
        assert min(g)>0
        n,den = disc(g),g[1]**2
        if best is None or n*best[1] < best[0]*den:
            best = (n,den,v)
        if n<0:
            print("COUNTEREXAMPLE (a,b,c), q, gamma, discriminant:",v,q,g,n)
            raise SystemExit
    n,den,v = best
    print("q, minimizer of Delta/gamma1^2, floor(10^6 * minimum):",
          q,v,10**6*n//den)

# Recover the entire polynomial Delta(2+z) by signed Kronecker substitution.
# Each flag-count polynomial has nonnegative coefficients, also after shifting.
# At q=3 each partial flag injects, by choosing an extension, into the full
# ambient rank-1-through-5 flags, of which there are at most 3^(5D).
# Consequently the following bound controls every signed coefficient of Delta.
L = max(sum(abs(w[j]) for w in weights) for j in range(3)) * 3**(5*D)
bits = (10*L*L+1).bit_length()
B = 1 << bits
packed = evaluator(B+2,D)
def unpack(n):
    out = []
    while n:
        r = n & (B-1)
        if 2*r >= B:
            r -= B
        out.append(r)
        n = (n-r) >> bits
    return out or [0]

hard = []
degrees = []
for v in triples:
    co = unpack(disc(packed(v)))
    assert co[0] == disc(ev[2](v)) and sum(co) == disc(ev[3](v))
    degrees.append(len(co)-1)
    if min(co)<0 or co[0]<=0:
        hard.append(v)
print("Symbolic range: 7 <= a+b+c <=",D,"and 1 <= a <= b, c >= 1")
print("triples, certified Delta(q)>0 on [2,infinity), remaining, degree range:",
      len(triples),len(triples)-len(hard),len(hard),(min(degrees),max(degrees)))
print("First remaining triples:",hard[:12])
for v in ((1,1,5),(2,2,3),(1,5,1)):
    g = ev[2](v)
    print("Example: (a,b,c), q, gamma, Delta:",v,2,g,disc(g))
```
