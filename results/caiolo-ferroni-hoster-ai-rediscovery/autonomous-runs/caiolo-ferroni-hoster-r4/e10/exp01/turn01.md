```python
from functools import cache
from itertools import combinations, product
from math import comb, gcd
from random import Random
import sympy as sp

# W[A][j] is the coefficient of the flag count alpha(A) in gamma_j.
W = [[0]*5 for _ in range(256)]
for S in range(128):
    if S & (S << 1):
        continue
    T = 255 ^ S
    A = T
    while True:
        W[A][S.bit_count()] += (-1)**((T ^ A).bit_count())
        if not A:
            break
        A = (A-1) & T

@cache
def subtypes(l, b, k, m):
    # l whole m-point lines and b singleton components.
    out = []
    for p in range(l+1):
        for q in range(l-p+1):
            s = k-2*p-q
            if 0 <= s <= b:
                n = comb(l,p)*comb(l-p,q)*m**q*comb(b,s)
                out.append((p,q+s,n))
    return out

@cache
def flags(l, b, A, m):
    if not A:
        return 1
    k = A.bit_length()
    if k > 2*l+b:
        return 0
    rest = A ^ (1 << (k-1))
    return sum(n*flags(p,s,rest,m) for p,s,n in subtypes(l,b,k,m))

def uniform_vector(l, b, m, base):
    ans = [0]*5
    for A in range(256):
        if base:
            n = flags(l,b,A,m)
        elif A & 128:
            n = flags(l,b,A ^ 128,m) - flags(l,b,A,m)
        else:
            continue
        for j,w in enumerate(W[A]):
            ans[j] += w*n
    return ans

# Each flag uses at most one singleton label on a given whole line.
# Hence the answer is symmetric multiaffine in its whole-line sizes.
# Row k below multiplies e_k(m_i-2 : i whole).
shapes = [(6,0),(5,1),(5,0),(4,2),(4,1),(3,3)]
C = {}
for l,b in shapes:
    V = sp.Matrix([[comb(l,k)*z**k for k in range(l+1)] for z in range(l+1)])
    D = V.inv()*sp.Matrix([uniform_vector(l,b,z+2,(l,b)==(6,0)) for z in range(l+1)])
    assert all(v.is_Integer for v in D)
    C[l,b] = [tuple(map(int,D.row(k))) for k in range(l+1)]
assert C[6,0][0][0] == comb(11,8)  # all lines of size 2 give U_{9,12}
print("SHIFTED_ELEMENTARY_TABLE =", C, flush=True)

@cache
def value(sizes, b):
    e = [1]
    for m in sizes:
        e = [a+(m-2)*v for a,v in zip(e+[0],[0]+e)]
    return tuple(sum(u*row[j] for u,row in zip(e,C[len(sizes),b])) for j in range(5))

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

# A flat has -1 for a whole line, 0 for an empty line, and a positive
# singleton label otherwise.
def rank(F):
    return sum(2 if x == -1 else int(x != 0) for x in F)

def meet_rank(F,J):
    return rank(tuple(x if y == -1 or x == y else y if x == -1 else 0
                      for x,y in zip(F,J)))

def delta(m,F):
    return value(tuple(sorted(n for n,x in zip(m,F) if x == -1)),
                 sum(x > 0 for x in F))

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p) if p else 0
    return [v//d for v in p] if d else []

def negrem(a,b):
    a = list(a)
    while len(a) >= len(b):
        shift = len(a)-len(b)
        u = a[-1]*(1 if b[-1] > 0 else -1)
        a = [abs(b[-1])*v for v in a]
        for j,v in enumerate(b):
            a[j+shift] -= u*v
        a = primitive(a)
    return [-v for v in a]

def variations(a):
    s = [v > 0 for v in a if v]
    return sum(i != j for i,j in zip(s,s[1:]))

def sturm(g):
    a = primitive(list(g))
    assert a and a[0] != 0
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        a,b = b,negrem(a,b)
    if len(seq[-1]) > 1:
        t = sp.Symbol("t")
        p = sp.Poly.from_list(list(reversed(g)),t).sqf_part()
        return sturm(tuple(map(int,reversed(p.all_coeffs()))))
    return (len(seq[0])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]))

m = (2,3,4,5,7,11)
demo = [(0,1,-1,-1,-1,-1),(-1,-1,-1,1,1,1),
        (-1,-1,1,2,-1,2),(-1,-1,2,-1,2,-1)]
assert all(meet_rank(f,h) <= 7 for f,h in combinations(demo,2))
g = value(m,0)
for f in demo:
    g = add(g,delta(m,f))
print("MIXED_EXAMPLE", m, demo, g, sturm(g), flush=True)

def labeled_flats(m, l,b):
    for whole in combinations(range(6),l):
        other = sorted(set(range(6))-set(whole))
        for single in combinations(other,b):
            f = [0]*6
            for i in whole:
                f[i] = -1
            for labels in product(*(range(1,m[i]+1) for i in single)):
                for i,v in zip(single,labels):
                    f[i] = v
                yield tuple(f)

def resources(m,F):
    # In the modular product, two rank-9 flats conflict iff they lie
    # in a common rank-10 flat. Return all such upper flats as keys.
    choices = [(i, range(1,m[i]+1) if x == 0 else (x,))
               for i,x in enumerate(F) if x != -1]
    keys = [(i,) for i,x in enumerate(F) if x == 0]
    for (i,L),(j,R) in combinations(choices,2):
        keys.extend((i,a,j,b) for a in L for b in R)
    return keys

rng = Random(730309)
seen = set()
outcomes = {}
def test(g,m,pack):
    if g in seen:
        return
    seen.add(g)
    d,u,v = sturm(g)
    outcomes[d,u,v] = outcomes.get((d,u,v),0)+1
    if u-v != d:
        print("DEFICIT", m, list(pack), g, (d,u,v), flush=True)
        raise SystemExit

for m in [(2,)*6,(3,)*6,(6,)*6,(2,2,2,3,3,3),(2,3,4,5,7,11),
          (2,2,3,3,5,43),(3,3,3,9,9,9),(2,3,5,7,11,17)]:
    triples = list(labeled_flats(m,3,3))
    doubles = list(labeled_flats(m,4,1))
    root = value(m,0)
    test(root,m,[])
    for l,b in [(5,1),(5,0),(4,2)]:
        for f in labeled_flats(m,l,b):
            test(add(root,delta(m,f)),m,[f])
    before = len(seen)
    longest = 0
    for rep in range(30):
        pack,used,g = [],set(),root
        bigshape = [None,(4,2),(5,0)][rep%3]
        if bigshape:
            big = rng.choice(list(labeled_flats(m,*bigshape)))
            pack.append(big)
            g = add(g,delta(m,big))
        else:
            big = None
        rng.shuffle(triples)
        rng.shuffle(doubles)
        if (rep//3)%3 == 0:
            order = doubles+triples
        elif (rep//3)%3 == 1:
            order = triples+doubles
        else:
            order = doubles+triples
            rng.shuffle(order)
        for f in order:
            if big is not None and meet_rank(f,big)>7:
                continue
            keys = resources(m,f)
            if not used.isdisjoint(keys):
                continue
            used.update(keys)
            pack.append(f)
            g = add(g,delta(m,f))
            test(g,m,pack)
        assert all(meet_rank(f,h)<=7 for f,h in combinations(pack,2))
        longest = max(longest,len(pack))
    print("SIZES", m, "new greedy quartics", len(seen)-before,
          "largest packing", longest, flush=True)
print("DISTINCT_QUARTICS", len(seen), "SQF_DEGREE_AND_STURM_VARIATIONS", outcomes)
```
