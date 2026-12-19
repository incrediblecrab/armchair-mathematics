```python
from collections import defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import combinations
from math import prod

# Columns from the exact Schur and coarse-cutoff computation in turn 1.
rows = [
    ((0,-2,2),176,540), ((0,-1,1),171,601), ((1,-3,-4),170,612),
    ((1,-1,1),173,569), ((2,-1,-3),169,624),
]
U = max(row[2] for row in rows)
assert 1*2*4*6*10*12 > U  # at most five distinct primes
N = 6*U                   # t/phi(t) <= omega(t)+1
primes = [[] for _ in range(N+1)]
phi = list(range(N+1))
for p in range(2,N+1):
    if not primes[p]:
        for t in range(p,N+1,p):
            primes[t].append(p)
            phi[t] -= phi[t]//p

groups = defaultdict(list)
for t in range(2,N+1):
    if 6 <= phi[t] <= U:
        groups[phi[t]].append(t)
groups = {D:ts for D,ts in sorted(groups.items()) if len(ts) >= 2}

@cache
def signed(t):
    es = [(1,1)]
    for p in primes[t]:
        es += [(e*p,-s) for e,s in es]
    return es

@cache
def A_upper(t):
    # At a primitive t-th root, t/|Phi'_t| after normalization
    # uses numerator factors <=2 and denominator factors >=4/e.
    v = Q(phi[t],t)
    for e,s in signed(t):
        if e != 1:
            v *= 2 if s == -1 else Q(e,4)
    return v

@cache
def coeffs(t):
    D = phi[t]
    f = [1]+[0]*D
    for e,s in signed(t):
        d = t//e
        if s == 1:
            for j in range(D,d-1,-1):
                f[j] -= f[j-d]
        else:
            for j in range(d,D+1):
                f[j] += f[j-d]
    assert f[-1] == 1 and f == f[::-1]
    return tuple(f)

def residue(t,a,b,c):
    B,C = b+3,c+2*a
    v0=v1=v2=v3=v4=v5=0
    for h in reversed(coeffs(t)):
        v0,v1,v2,v3,v4,v5 = (
            h-v5, v0-a*v5, v1-B*v5, v2-C*v5, v3-B*v5, v4-a*v5
        )
    return (v0,v1,v2,v3,v4,v5)

def check_hit(tr,n,m):
    import sympy as sp
    x = sp.Symbol("x")
    a,b,c = tr
    F = sp.Poly.from_list([1,a,b+3,c+2*a,b+3,a,1],x,domain=sp.ZZ)
    S = sp.Poly(sp.cyclotomic_poly(n,x)+sp.cyclotomic_poly(m,x),x,domain=sp.ZZ)
    quotient = S.exquo(F)
    assert S == F*quotient and F.is_irreducible and not F.is_cyclotomic
    content, fs = S.factor_list()
    cyclo = [(g,h) for g,h in fs if g.is_cyclotomic]
    other = [(g,h) for g,h in fs if not g.is_cyclotomic]
    stripped = S
    for g,h in cyclo:
        for _ in range(h):
            stripped = stripped.exquo(g)
    one = sp.Poly(1,x,domain=sp.ZZ)
    assert stripped == content*prod((g**h for g,h in other),start=one)
    print("EXACT HIT",tr,n,m,"content",content,"cyclotomics",cyclo,
          "noncyclotomics",other,"counterexample",sum(h for _,h in other)>=2,flush=True)

print("Trace; coarse D; ordinary and odd-doubling survivors (count, largest D, witness);"
      " exact orders, exact pairs, residue hits")
for tr0,k,upper in rows:
    u = Q(128,k)
    H = 16
    tail = 1-u**(H+1)/(1-u)
    assert tail > 0
    powers = [u**j for j in range(H+1)]
    survivors = [[],[]]
    for D,ts in groups.items():
        if D > upper:
            break
        growth = 2*Q(k,128)**D
        need = {}
        for t in ts:
            # Off-circle loss per root: use the actual small Mobius factors;
            # for d>H, their product is >= 1-sum_{d>H} u^d.
            B = tail
            for e,s in signed(t):
                d = t//e
                if d <= H:
                    B *= 1-powers[d] if s == 1 else 1/(1+powers[d])
            q = growth*B**2/A_upper(t)
            need[t] = -(-q.numerator//q.denominator)
        for n,m in combinations(ts,2):
            odd = int(m == 2*n and n%2 == 1)
            # At the separated order sqrt(|Res|) >= q/(nm);
            # divisibility bounds sqrt(|Res|) by 1 or 8, respectively.
            if min(need[n],need[m]) <= (8 if odd else 1)*n*m:
                survivors[odd].append((D,n,m))
    def summary(xs):
        return (len(xs), max(xs) if xs else None)
    for tr in (tr0,(-tr0[0],tr0[1],-tr0[2])):
        # Independently search the entire coarse range, including orders
        # excluded by the sharper derivative and off-circle bounds.
        orders = pairs = hits = 0
        for D,ts in groups.items():
            if D > upper:
                break
            seen = defaultdict(list)
            for m in ts:
                r = residue(m,*tr)
                for n in seen.get(tuple(-v for v in r),()):
                    hits += 1
                    check_hit(tr,n,m)
                seen[r].append(m)
            orders += len(ts)
            pairs += len(ts)*(len(ts)-1)//2
        print(tr,upper,*(summary(xs) for xs in survivors),orders,pairs,hits,flush=True)
```
