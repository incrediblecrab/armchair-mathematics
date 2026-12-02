```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod

types = [(i, j) for i in range(1, 6) for j in range(1, 7-i)]

def profiles(start, room, p=()):
    yield p
    for h in range(start, len(types)):
        i, j = types[h]
        k = i+j-1
        if k <= room:
            yield from profiles(h, room-k, p+((i, j),))

def rank(p):
    return sum(i+j-1 for i, j in p)

P = sorted(profiles(0, 5), key=rank)
data = {}
for p in P:
    A, B = sum(i for i,j in p), sum(j for i,j in p)
    den = prod(factorial(i)*factorial(j) for i,j in p)
    den *= prod(factorial(n) for n in Counter(p).values())
    q, rem = divmod(factorial(A)*factorial(B), den)
    assert rem == 0
    data[p] = A, B, q

@cache
def component_flats(i, j):
    return {p: comb(i,A)*comb(j,B)*q for p,(A,B,q) in data.items()
            if A <= i and B <= j}

# chains[p][T] counts chains ending at a fixed flat of profile p,
# including its own rank in T but never including rank zero.
chains = {(): {0: 1}}
for p in P[1:]:
    below = Counter({(): 1})
    for i, j in p:
        nxt = Counter()
        for u, m in below.items():
            for v, n in component_flats(i,j).items():
                nxt[tuple(sorted(u+v))] += m*n
        below = nxt
    assert below.pop(p) == 1
    kbit = 1 << (rank(p)-1)
    flags = Counter()
    for u, n in below.items():
        for T, m in chains[u].items():
            flags[T | kbit] += n*m
    chains[p] = flags

# Theorem 4.9: signed contribution of a rank-T flag to each gamma_i.
weight = [[0]*3 for T in range(32)]
for S in range(16):
    if S & (S << 1):
        continue
    U = 31 ^ S
    for T in range(32):
        if T & ~U == 0:
            weight[T][S.bit_count()] += (-1)**((U ^ T).bit_count())

# Exact coefficients of gamma_i in binom(a,A) binom(b,B).
C = defaultdict(lambda: [0]*3)
for p, flags in chains.items():
    A, B, q = data[p]
    for T, m in flags.items():
        for h in range(3):
            C[A,B][h] += q*m*weight[T][h]
assert all(v == C[B,A] for (A,B),v in list(C.items()))

@cache
def gamma(a,b):
    return tuple(sum(comb(a,A)*comb(b,B)*v[h] for (A,B),v in C.items())
                 for h in range(3))

def disc(a,b):
    c,d,e = gamma(a,b)
    return d*d-4*c*e

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

# Newton coefficients on the two rays and the quadrant covering the
# whole admissible domain up to symmetry. Nonnegative coefficients and
# a positive constant coefficient prove strict positivity everywhere.
regions = [(2,6,False), (3,5,False), (4,4,True)]
def certificate(f, degree, region):
    a,b,quadrant = region
    rows = [differences([f(a+i,b+j) for j in range(degree+1)])
            for i in range(degree+1 if quadrant else 1)]
    return [v for col in zip(*rows) for v in differences(list(col))]

print("profile counts by rank:", sorted(Counter(map(rank,P)).items()))
for a,b in [(2,6),(3,5),(4,4),(2,20),(10,10)]:
    print("sample (a,b), gamma, discriminant:", (a,b), gamma(a,b), disc(a,b))

for region in regions:
    c = certificate(disc,10,region)
    print("disc Newton certificate: region, constant, minimum, #negative:",
          region,c[0],min(c),sum(v<0 for v in c))

# Try a smaller, degree-five certificate: one negative test value for
# every gamma quadratic, with positive constant and leading coefficients.
for t in (8, 6, 4, 10, 12, 16, 5, 3, 2):
    def sep(a,b):
        c,d,e = gamma(a,b)
        return t*d-t*t*c-e  # -t^2 G(-1/t)
    certs = [certificate(sep,5,r) for r in regions]
    if all(min(c)>=0 and c[0]>0 for c in certs):
        print("common separator t:",t)
        for r,c in zip(regions,certs):
            print("separator Newton coefficients (b order outer, a order inner):",r,c)
        break
else:
    print("no common separator certified by tested shifts")
for h in (0,2):
    print("gamma",h,"(constant, min Newton coefficient) by region:",
          [(c[0], min(c)) for r in regions
           for c in [certificate(lambda a,b: gamma(a,b)[h],5,r)]])
```
