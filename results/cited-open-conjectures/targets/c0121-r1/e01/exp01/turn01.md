```python
from collections import defaultdict
from fractions import Fraction
from math import comb

# Exponents in (u,v,w,z) order.
U, V, W, VZ, WZ = (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,1,0,1), (0,0,1,1)
A, B, C = (U,V,W), (U,W,VZ), (U,VZ,WZ)
families = ((1,1,1), (2,1,1), (1,2,1), (1,1,2))

def mul(P, terms):
    out = defaultdict(int)
    for (i,j,k,l), x in P.items():
        for I,J,K,L in terms:
            out[i+I,j+J,k+K,l+L] += x
    return out

def hpower(r):
    P = {}
    for i in range(r+1):
        l = r-i
        for j in range(l+1):
            m = comb(r,i)*comb(l,j)
            for s in range(i+1):
                P[i,j,l-j+s,l] = m*comb(i,s)
    return P

def inspect(P, shift):
    best_n, best_d, witness = None, 1, None
    slices = triples = bad = gaps = nonuni = 0
    first_bad = first_nonuni = None
    for d in range(4):
        groups = defaultdict(dict)
        for e, val in P.items():
            groups[e[:d]+e[d+1:]][e[d]] = val
        slices += len(groups)
        for fixed, row in groups.items():
            lo, hi = min(row), max(row)
            gaps += (hi-lo+1 != len(row))
            vals = [row.get(q,0) for q in range(lo,hi+1)]
            fell = False
            for x,y in zip(vals, vals[1:]):
                if fell and x < y:
                    nonuni += 1
                    if first_nonuni is None:
                        other_shift = shift[:d]+shift[d+1:]
                        first_nonuni = ("uvwz"[d], tuple(x-y for x,y in zip(fixed,other_shift)),
                                        lo-shift[d], vals)
                    break
                fell |= x > y
            for t in range(1,len(vals)-1):
                left, mid, right = vals[t-1], vals[t], vals[t+1]
                den = left*right
                if not den:
                    continue
                triples += 1
                num = mid*mid
                better = best_n is None or num*best_d < best_n*den
                if better or (num < den and first_bad is None):
                    q = lo+t
                    e = fixed[:d]+(q,)+fixed[d:]
                    cert = ("uvwz"[d], tuple(x-y for x,y in zip(e,shift)), (left,mid,right))
                    if better:
                        best_n, best_d, witness = num, den, cert
                    if num < den and first_bad is None:
                        first_bad = cert
                bad += (num < den)
    return Fraction(best_n,best_d), witness, (slices,triples,bad,gaps,nonuni), first_bad, first_nonuni

small = {}
for a,b,c in families:
    S = {(0,0,0,0): 1}
    for terms in [A]*a+[B]*b+[C]*c:
        S = mul(S,terms)
    small[a,b,c] = S

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def coeff(r, fam, e):
    total = 0
    for (I,J,K,L), m in small[fam].items():
        i,j,k,l = e[0]-I,e[1]-J,e[2]-K,e[3]-L
        if l == r-i and 0 <= i <= r:
            total += m*comb(r,i)*binom(l,j)*binom(i,k-l+j)
    return total

history = {f: [] for f in families}
totals = [0]*5
first_bad = first_nonuni = global_best = None
for r in range(1,33):
    base = mul(mul(mul(hpower(r),A),B),C)
    for fam,extra in zip(families,(None,A,B,C)):
        a,b,c = fam
        P = base if extra is None else mul(base,extra)
        shift = (a+c+r, a+b, b+c+r, r)
        assert sum(P.values()) == 3**(a+b+c)*4**r
        ratio, cert, counts, bad, nonuni = inspect(P,shift)
        name, alpha, triple = cert
        d = "uvwz".index(name)
        rebuilt = tuple(coeff(r,fam,tuple(x+y+(delta if j==d else 0)
                              for j,(x,y) in enumerate(zip(alpha,shift)))) for delta in (-1,0,1))
        assert rebuilt == triple
        history[fam].append(ratio)
        totals = [x+y for x,y in zip(totals,counts)]
        if global_best is None or ratio < global_best[0]:
            global_best = (ratio,r,fam,cert)
        if bad is not None and first_bad is None:
            first_bad = (r,fam,bad)
        if nonuni is not None and first_nonuni is None:
            first_nonuni = (r,fam,nonuni)
    print("r",r,"min",str(min(history[f][-1] for f in families)),flush=True)
print("families:",families)
for r in (1,4,8,16,24,32):
    print("r",r,"family minima",*[str(history[f][r-1]) for f in families])
print("strictly decreasing by family:",
      [all(x>y for x,y in zip(h,h[1:])) for h in history.values()])
print("total nonzero slices, positive-neighbor triples, LC violations, gapped slices, nonunimodal slices:",totals)
print("global minimum (ratio,r,(a,b,c),(direction,Laurent center,triple)):",global_best)
print("first LC violation:",first_bad,"first nonunimodal slice:",first_nonuni)
```
