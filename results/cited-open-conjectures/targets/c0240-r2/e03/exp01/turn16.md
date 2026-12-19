```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
from random import Random

# Close the positive-dimensional c=8 survivors from turn 15.
# Every passing plane has one of two forms:
# (i) four full antipodal pairs; (ii) two full order-three cosets
# and two points of a third. In (i), split each pair into two labeled
# layers. Each projection of a compatible hole family is compatible
# for a four-point complement in the quotient. By turn 3 there are
# at most 16 choices per projection, hence at most 16^2=256 holes.
# In (ii) the two partial points may be translated within their coset.
lines = [
    ("00000011",6,"01234501"), ("00000011",6,"01234502"),
    ("00000011",6,"01234503"), ("00000011",8,"01245604"),
    ("00000111",5,"01234012"), ("00000111",5,"01234013"),
    ("00000111",6,"01234024"), ("00001111",4,"01230123"),
    ("00001111",5,"01230123"), ("00001122",4,"01230202"),
    ("00011122",3,"01201201"), ("00011222",3,"01201012"),
    ("00111112",5,"01012340"), ("00111112",5,"02012340"),
    ("00111122",4,"02012302"), ("00111122",4,"02012313"),
    ("00112233",2,"01010101"), ("00112234",2,"01010100"),
    ("00112244",2,"01010101"), ("00122344",2,"01001001"),
    ("00122344",2,"01001101"), ("01112223",3,"00120120"),
    ("01112223",3,"00120121"), ("01122334",2,"00101010"),
    ("01122334",2,"00101011"), ("01234567",1,"00000000"),
    ("01234568",1,"00000000"), ("01234578",1,"00000000"),
    ("02345679",1,"00000000"),
]
T = list(combinations_with_replacement(range(8),3))

def record(pool,n,C):
    if len(set(C)) != 8:
        return
    g = gcd(n,*C)
    n,C = n//g,tuple(c//g for c in C)
    lab = {}
    sig = bytes(lab.setdefault((C[i]+C[j]+C[k])%n,len(lab)) for i,j,k in T)
    if sig not in pool or (n,C)<pool[sig]:
        pool[sig] = n,C

def affine(n,C):
    return min(tuple(sorted(a*(j-i)%n for j in C)) for i in C
               for a in range(1,n) if gcd(n,a)==1)

cache = set()
line_counts = []
for xx,D,ff in lines:
    X,F = tuple(map(int,xx)),tuple(map(int,ff))
    v = [sum(X[i] for i in t) for t in T]
    ks = {abs(a-b) for a,b in combinations(v,2) if a!=b}
    # Any additional ternary equality forces D*k*y=0. Denominator
    # 31 avoids all of these; smaller extras reduce representative size.
    assert max(ks)<31 and gcd(D,31)==1
    den = {D*k for k in ks}|set(range(1,32))
    pool = {}
    for q in sorted(den):
        n = lcm(D,q)
        for j in range(q):
            C = tuple((f*(n//D)+j*x*(n//q))%n for x,f in zip(X,F))
            record(pool,n,C)
    line_counts.append(len(pool))
    cache.update((n,affine(n,C)) for n,C in pool.values())
print("29 lines: ternary types by line",line_counts,
      "affine_representatives",len(cache),flush=True)

# Parametrize the nonperiodic plane by K, a+K, and {b,b+1/3}.
U = (0,0,0,1,1,1,0,0)
V = (0,0,0,0,0,0,1,1)
F = (0,1,2,0,1,2,0,1)
def plane(pool,n,a,b):
    assert n%3==0
    record(pool,n,tuple((x*a+y*b+f*(n//3))%n for x,y,f in zip(U,V,F)))

def bez(a,b):
    if not b:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

vectors = [(sum(U[i] for i in t),sum(V[i] for i in t),sum(F[i] for i in t)) for t in T]
cuts = {(a-x,b-y,(f-h)%3) for (a,b,f),(x,y,h) in combinations(vectors,2)
        if (a,b)!=(x,y)}
dmax = max(abs(a*y-b*x) for a,b,f in cuts for x,y,h in cuts)
assert dmax==9
alltypes = {}
# Two independent extra equalities give order dividing 3*|det| <= 27.
for n in range(3,28,3):
    for a in range(n):
        for b in range(n):
            plane(alltypes,n,a,b)
# Exactly one independent equality: enumerate each component. A generic
# parameter of order 31 avoids every independent ternary equality because
# its slope numerator is a nonzero 2-by-2 determinant of magnitude <=9.
for u,v,f in cuts:
    g,h,k = bez(u,v)
    for j in range(g):
        q = 3*g
        n = q*31
        a = (31*h*(3*j-f)+q*(v//g))%n
        b = (31*k*(3*j-f)-q*(u//g))%n
        assert (u*a+v*b+f*(n//3))%n==0
        plane(alltypes,n,a,b)
# No extra equality: use free parameters of coprime orders >3.
n = 3*31*37
plane(alltypes,n,n//31,n//37)

# Find smaller representatives, retaining the exhaustive signature set.
small = {}
for n in range(3,91,3):
    for a in range(n):
        for b in range(n):
            plane(small,n,a,b)
    if alltypes.keys() <= small.keys():
        break
assert small.keys() <= alltypes.keys()
reps = {k:min(r,small.get(k,r)) for k,r in alltypes.items()}
cache.update((n,affine(n,C)) for n,C in reps.values())
print("two-full-triples plane: labeled ternary types",len(reps),
      "representative_orders",sorted(Counter(n for n,C in reps.values()).items()),
      "all lines+plane affine representatives",len(cache),flush=True)

def rank(xs):
    piv = {}
    for x in xs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def code(n,C):
    W = tuple(sorted(C if n>=16 else set(range(n))-set(C)))
    d = len(W)
    if not d:
        return []
    windows = [tuple((i+t)%n for i in W) for t in range(n)]
    inc = [[t for t,w in enumerate(windows) if i in w] for i in range(n)]
    fixed = dict(zip(W,(1<<i for i in range(d))))
    free = sorted(set(range(n))-set(W))
    init = []
    for w in windows:
        h = {0}
        for i in w:
            if i in fixed:
                h |= {x^fixed[i] for x in h}
        init.append(h)
    rng = Random(n+sum(1<<i for i in C))
    for _ in range(100):
        col = [fixed.get(i,0) for i in range(n)]
        spans = [s.copy() for s in init]
        rng.shuffle(free)
        for i in free:
            bad = set.union(*(spans[t] for t in inc[i]))
            good = [x for x in range(1,1<<d) if x not in bad]
            if not good:
                break
            col[i] = v = rng.choice(good)
            for t in inc[i]:
                h = spans[t]
                h |= {v^x for x in h}
        else:
            assert all(rank(col[i] for i in w)==d for w in windows)
            return col
    return None

counts = Counter()
missing = []
for n,C in sorted(cache):
    if code(n,C) is not None:
        counts["independent rank certificate"] += 1
    elif n<=27 and n-8>=4:
        counts["earlier exhaustive order scan"] += 1
    else:
        missing.append((n,C))
print("c8 all positive-dimensional pair strata: representatives",len(cache),
      "largest_order",max(n for n,C in cache),"certificates",dict(counts),
      "unresolved",missing,
      "OPT_SURPLUS_ZERO" if not missing else "NOT_CLOSED",flush=True)
```
