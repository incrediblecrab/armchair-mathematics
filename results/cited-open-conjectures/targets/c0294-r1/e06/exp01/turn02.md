```python
from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def hbad(c,k):
    return ((c+1)*k+1)//4 - 1

# A hypergeometric count is a sum of independent Bernoullis in law:
# z^k P(1+1/z) is proportional to the (r-k)th derivative of
# (z+1)^d z^(r-d), so its zeros are in [-1,0] by Rolle.
# P is the count pgf and thus has only nonpositive roots.
# For a one-sided tail of m Bernoullis of fixed total mean m/2,
# choose a maximizer with the fewest interior parameters. On varying
# two interior parameters with fixed sum the objective is affine in
# their product; hence all interior parameters are equal.
@lru_cache(None)
def worst_lower(m,h):
    best = sum(comb(m,j) for j in range(h+1))
    den = 1 << m
    arg = (0,m)
    tested = 0
    for a in range(h+1):  # deterministic ones; a>h gives zero
        A = m-2*a
        for t in range(A//2+1,m-a+1):
            # t equal interior parameters A/(2t); all others are zero.
            B = 2*t-A
            D = (2*t)**t
            term = total = B**t
            for j in range(min(h-a,t)):
                term = term*(t-j)*A//((j+1)*B)
                total += term
            tested += 1
            if total*den > best*D:
                best,den,arg = total,D,(a,t)
    return F(best,den),arg,tested

residual = []
exceptions = []
audits = {}
for c in range(5,127):
    # Larger n were already rigorously excluded in Turn 1.
    cap = 220 if c==5 else 126
    for k in range(1,cap//c+1):
        m,h = (c-1)*k,hbad(c,k)
        tail,arg,ncases = worst_lower(m,h)
        audits[m,h] = ncases
        if arg != (0,m):
            exceptions.append((c,k,arg))
        ub = 2*c*k*tail
        if ub >= 1:
            residual.append((c*k,c,k,ub))
print("one-sided extrema: distinct (m,h), extremal laws evaluated, exceptions:",
      len(audits),sum(audits.values()),exceptions)
for c0 in (5,6):
    bad = sorted(x for x in residual if x[1]>=c0)
    print("largest residuals (n,c,k,exact union bound), c>=",c0,bad[-4:])
print("remaining k>=2 pairs by c:", sorted(Counter(c for n,c,k,p in residual if k>=2).items()))

def bin_R(c,k):
    delta = F(3,8) if c==5 else (1-F(2*c,2**(c-1)))*(1-F(c-1,3*(c-3)))
    B = factorial(c-1)
    alpha = delta/B
    return int(F(k-1,B)/alpha**k + F(k*(k+1),2)/alpha)+1

limits = [(bin_R(c,k),c,k) for n,c,k,p in residual if k>=2]
print("largest sufficient factorial-bin R after sharper concentration:",max(limits))

# Resolve the near miss (7,4,2) if two bad roots within one class
# necessarily overlap often enough. All bad-root counts have denominator
# C(4,2)^6, conditional on the pair of selected roots in that class.
def polyprod(factors):
    out = [1]
    for f in factors:
        g = [0]*(len(out)+len(f)-1)
        for i,v in enumerate(out):
            for j,w in enumerate(f):
                g[i+j] += v*w
        out = g
    return out

@lru_cache(None)
def single_root(c,r,k):
    H = hbad(c,k)
    fac = [tuple(comb(d,j)*comb(r-d,k-j) for j in range(k+1))
           for d in range(r+1)]
    vals = []
    for p in combinations_with_replacement(range(r+1),c-1):
        if 2*sum(p)!=(c-1)*r:
            continue
        v = polyprod(fac[d] for d in p)
        vals.append((sum(v[:H+1])+sum(v[-H-1:]),p))
    return sorted(vals,reverse=True)

vals = single_root(7,4,2)
best = vals[0][0]
print("top single-root profiles at (7,4,2):",vals[:4])
assert [p for num,p in vals if num==best] == [(2,)*6]
second = next(num for num,p in vals if num<best)
rows = []
for s in (0,1,2):
    # Two subsets of size two with intersection s.
    u,v = {0,1},set(range(s))|set(range(2,4-s))
    assert len(v)==2 and len(u&v)==s
    rows.append(Counter((len(u&set(P)),len(v&set(P))) for P in combinations(range(4),2)))
pairs = []
for overlaps in combinations_with_replacement(range(3),6):
    p = {(0,0):1}
    for s in overlaps:
        q = Counter()
        for (x,y),a in p.items():
            for (i,j),b in rows[s].items():
                q[x+i,y+j] += a*b
        p = q
    assert sum(p.values())==6**6
    joint = sum(a for (x,y),a in p.items() if abs(x-6)>=3 and abs(y-6)>=3)
    pairs.append((joint,overlaps))
minimum = min(pairs)
pairub = F(7*max(best+second,2*best-minimum[0]),6**6)
print("balanced-profile pair intersection min and attaining overlaps:",minimum)
print("pair union caps (at least one nonmax, both max), denominator:",best+second,2*best-minimum[0],6**6)
print("class-wise union bound at (7,4,2):",pairub)

# Locate the next smallest ambient order using only the certificates tested.
first = None
for order in range(1,65):
    for c in range(6,order+1):
        if order % c: continue
        r = order//c
        if (c-1)*r%2: continue
        for k in range(2,r-1):
            if (c,r,k)==(7,4,2) and pairub<1: continue
            worst,p = single_root(c,r,k)[0]
            ub = F(c*k*worst,comb(r,k)**(c-1))
            if ub>=1:
                first = order,(c,r,k),ub,p
                break
        if first: break
    if first: break
print("first remaining triple by ambient order after the two-root test:",first)
```
