```python
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations, permutations
from math import factorial, prod

@cache
def orders(r):
    by_degree = [[] for _ in range((r-1)//2 + 1)]
    for p in permutations(range(r)):  # earliest block minimum first
        asc = sum(1 << i for i in range(r-1) if p.index(i) < p.index(i+1))
        if asc & (asc << 1) or asc >> (r-2):
            continue
        masks = tuple(accumulate((1 << j for j in reversed(p)), int.__or__))
        by_degree[asc.bit_count()].append(masks)
    return by_degree

@cache
def decreasing(a):
    return prod(F(v,s) for v,s in zip(a,accumulate(a)))

def row(a):
    r, n = len(a), sum(a)
    sizes = [0]
    for v in a:
        sizes += [s+v for s in sizes]
    g = []
    for group in orders(r):
        total = 0
        for masks in group:
            q, rem = divmod(factorial(n), prod(sizes[m] for m in masks))
            assert rem == 0
            total += q
        g.append(total * prod(a))

    # Check every coefficient against disjoint runs and Boolean inversion.
    exact, chk = {}, [0]*len(g)
    for s in range(1 << (r-2)):
        if s & (s << 1):
            continue
        b = [0] + [i+1 for i in range(r-2) if s >> i & 1] + [r]
        z = factorial(n)*prod(decreasing(a[i:j]) for i,j in zip(b,b[1:]))
        exact[s] = z - sum(v for u,v in exact.items() if u & s == u)
        chk[s.bit_count()] += exact[s]
    assert chk == g and min(g) > 0
    return tuple(g)

def signed_num(g, cut, sign):
    p,q = cut.numerator,cut.denominator
    d = len(g)-1
    return sign*sum(c*(-p)**j*q**(d-j) for j,c in enumerate(g))

def margin(a, g, cut, sign):
    return F(signed_num(g,cut,sign), factorial(sum(a))*cut.denominator**(len(g)-1))

rows = {}
for r in (6,7):
    R = {}
    for n in range(r,16):
        for inner in combinations(range(2,n),r-2):
            b = (0,1)+inner+(n,)
            a = tuple(j-i for i,j in zip(b,b[1:]))
            R[a] = row(a)
    rows[r] = R
    cut,sign = (F(1,10),-1) if r == 6 else (F(2,3),1)
    worst = min((margin(a,g,cut,sign),a) for a,g in R.items())
    assert worst[0] > 0
    print("rank",r,"independently matched exact rows",len(R),
          "cut y",cut,"minimum signed W and witness",worst,flush=True)

# Seek a first cut repairable solely by swapping blocks 2 and 3 of a bad flag.
# If their sizes are (c,1), c>1, the rank-two interval has precisely two
# parallel classes, of sizes c and 1. Its other refinement is forced.
def swap(a):
    return (a[0],a[2],a[1])+a[3:]

R = rows[7]
candidates = {F(p,q) for q in range(1,129) for p in range(1,q)
              if 44*q <= 1000*p <= 53*q}
candidates.add(F(1248,28151))  # upper isolating endpoint of largest first root
repairs = []
for cut in candidates:
    bad = [a for a,g in R.items() if signed_num(g,cut,-1) <= 0]
    if all(a[1] > 1 and a[2] == 1 and swap(a) not in bad and
           signed_num(R[a],cut,-1)+signed_num(R[swap(a)],cut,-1)>0 for a in bad):
        repairs.append((len(bad),cut.denominator,cut.numerator,cut,bad))

if repairs:
    k,_,_,cut,bad = min(repairs)
    print("compact pooled rank-seven certificate: y =",cut,
          "individual failures",k,"unpaired-good-row minimum",
          min(margin(a,g,cut,-1) for a,g in R.items() if a not in bad))
    for a in sorted(bad):
        b = swap(a)
        u,v = margin(a,R[a],cut,-1), margin(b,R[b],cut,-1)
        print("bad",a,"forced partner",b,"signed W values",str(u),str(v),
              "paired sum",str(u+v),flush=True)
else:
    print("No simple forced-swap certificate at the candidate cuts.")
```
