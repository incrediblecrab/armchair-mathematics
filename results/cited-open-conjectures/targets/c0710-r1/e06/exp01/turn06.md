```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import factorint, primerange

targets = [(0,1,6,17,18,27), (0,1,7,14,25,27),
           (0,1,12,16,21,25), (0,2,4,21,25,27)]

def model(I):
    K = prod(I[1:])
    roots = sorted(-K//i for i in I[1:])
    r = roots[0]
    h = prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(x-r for x in roots))).items())
    return tuple((x-r)//(h*h) for x in roots), K,r,h

def disk(x,p):
    if x is None or x.denominator%p==0: return None
    return x.numerator*pow(x.denominator,-1,p)%p

def generators(e,x):
    if x is None: return (F(1),)*5
    a = [F(x-r) for r in e]
    if 0 in a: a[a.index(0)] = prod(t for t in a if t)
    return tuple(a)

def global_code(v,S):
    out = 0
    for j,x in enumerate(v[:4]):
        n = x.numerator*x.denominator
        m = int(n<0)
        n = abs(n)
        for k,p in enumerate(S,1):
            while n%p==0:
                n//=p
                m ^= 1<<k
        assert isqrt(n)**2==n
        out |= m<<(j*(1+len(S)))
    return out

def expand(basis):
    a = {0}
    for v in basis: a |= {x^v for x in a}
    return a

for I in targets:
    e,K,r,h = model(I)
    S = sorted({2}.union(*(factorint(y-x) for x,y in combinations(e,2))))
    G = [-1]+S
    good = [p for p in primerange(3,252) if p not in S]
    # Rational slopes in projective height <=300; this is discovery only.
    # All exhaustiveness tests below use places and global squareclasses.
    small = {}
    for p in good[:6]:
        residues = {j*j%p for j in range(p)}
        small[p] = {u for u in range(p) if prod(u+i for i in I)%p in residues}
    slopes = set()
    for v in range(1,301):
        filt = [(p,{(v*u)%p for u in a}) for p,a in small.items() if v%p]
        for u in range(-300,301):
            if gcd(u,v)!=1 or any(u%p not in a for p,a in filt): continue
            n = prod(u+v*i for i in I)
            if n>0 and isqrt(n)**2==n: slopes.add(F(u,v))
    known_x = {None,*map(F,e),F(-r,h*h)}
    known_x.update((F(K)/t-r)/(h*h) for t in slopes)
    W = [global_code(generators(e,x),S) for x in known_x]
    classes = sorted(expand(W))
    print("\nI",I,"nonbranch affine slopes height<=300",sorted(map(str,slopes)),
          "known rational points",6+2*(len(known_x)-6),"global Kummer span",len(classes))
    assert len(classes)<=32  # previous exact rank bound <=1 and full rational J[2]
    if len(classes)!=32:
        print("known points do not yet span the rank-bound ambient; not using coset sieve")
        continue
    choices = {b:[] for b in classes}
    best = []
    for p in good:
        sq = {j*j%p for j in range(p)}
        def char(n): return int(n%p not in sq)
        loc = {b:sum((sum(char(g) for k,g in enumerate(G)
                             if (b>>(j*len(G)+k))&1)%2)<<j for j in range(4))
               for b in classes}
        discs = {0:[None]}
        size = 1
        for x in range(p):
            a = [(x-t)%p for t in e]
            y2 = prod(a)%p
            if y2 not in sq: continue
            size += 1 if y2==0 else 2
            if 0 in a: a[a.index(0)] = prod(v for v in a if v)%p
            v = sum(char(a[j])<<j for j in range(4))
            discs.setdefault(v,[]).append(x)
        known = {disk(x,p) for x in known_x}
        def unknown(xs): return len(set(xs)-known)
        union = set(x for v in set(loc.values()) for x in discs.get(v,[]))
        best.append((len(union-known),size,p))
        for b in classes:
            xs = discs.get(loc[b],[])
            # For each possible global Kummer class, seek a good prime where
            # every compatible disk contains a known rational point. A full
            # Chabauty certificate must still prove uniqueness in these disks.
            if not unknown(xs):
                choices[b].append((p,tuple(sorted(-1 if x is None else x for x in xs))))
    print("best (unaccounted x-disks, #C(Fp), p)",sorted(best)[:8])
    print("classes with an empty local fiber",
          sum(any(not xs for p,xs in v) for v in choices.values()),"/32;",
          "classes with some known-disks-only prime",sum(map(bool,choices.values())),"/32")
    covered = set()
    greedy = []
    while True:
        candidates = [(sum(b not in covered and any(q==p for q,_ in v)
                           for b,v in choices.items()),-p) for p in good]
        n,mp = max(candidates)
        if not n: break
        p = -mp
        add = {b for b,v in choices.items() if b not in covered and any(q==p for q,_ in v)}
        needed = {x for b in add for q,xs in choices[b] if q==p for x in xs}
        greedy.append((p,n,sorted(needed)))
        covered |= add
    print("prospective Chabauty primes (p, new cosets, known x-disks; -1=infty)",greedy)
```
