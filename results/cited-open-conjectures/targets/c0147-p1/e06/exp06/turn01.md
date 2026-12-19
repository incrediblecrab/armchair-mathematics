```python
from functools import cache
from itertools import accumulate, permutations, product
from collections import Counter
from fractions import Fraction
from math import prod

@cache
def trim(s, d):
    """Subpartitions obtained by deleting exactly d cells, retaining padding."""
    if d < 0:
        return ()
    if d == 0:
        return (s,)
    return tuple(sorted({
        u for i, a in enumerate(s) if a > (s[i+1] if i+1 < len(s) else 0)
        for u in trim(s[:i] + (a-1,) + s[i+1:], d-1)
    }))

def interval(mu, beta):
    L, U = tuple(accumulate(mu)), tuple(accumulate(beta))
    out = []
    for p in product(*(range(l, u+1) for l, u in zip(L, U))):
        s = tuple(b-a for a, b in zip((0,)+p, p))
        if all(a >= b for a, b in zip(s, s[1:])):
            out.append(s)
    return sorted(out, reverse=True)

def sub(a, b):
    return all(x <= y for x, y in zip(a, b))

def skew_evaluator(k, w, q):
    # e_j(1,q,...,q^(k-1)) from its generating product.
    E = [1] + [0]*k
    for i in range(k):
        x = q**i
        for j in range(i+1, 0, -1):
            E[j] += x*E[j-1]
    perms = [(p, (-1)**sum(p[i] > p[j] for i in range(w) for j in range(i+1,w)))
             for p in permutations(range(w))]
    @cache
    def skew(a, b):
        if not sub(b, a):
            return 0
        if a == b:
            return 1
        mat = [[E[r] if 0 <= (r := a[i]-b[j]-i+j) <= k else 0
                for j in range(w)] for i in range(w)]
        ans = 0
        for p, sign in perms:
            v = sign
            for i, j in enumerate(p):
                v *= mat[i][j]
                if not v:
                    break
            ans += v
        assert ans >= 0
        return ans
    return skew

def schur_weight(cols, tau, k, skew):
    # Restrict an SSYT to the first i blocks of k letters.
    v = {(0,)*len(cols): 1}
    for i, size in enumerate(accumulate(tau), 1):
        cap = tuple(min(h, i*k) for h in cols)
        v = {a: sum(x*skew(a,b) for b,x in v.items() if x)
             for a in trim(cap, sum(cap)-size)}
    return v[cols]

def mac_paths(k):
    @cache
    def strip(a, b):
        if any(not (a[i] >= x >= a[i+1]) for i,x in enumerate(b)):
            return None
        e = Counter()
        for i, x in enumerate(b):
            if a[i] == x:
                continue
            for j in range(1, x+1):
                l = sum(y >= j for y in b[i+1:])
                if sum(y >= j for y in a[i+1:]) != l:
                    continue
                u, v = x-j, a[i]-j
                e[u+k*(l+1)] += 1
                e[v+1+k*l] += 1
                e[u+1+k*l] -= 1
                e[v+k*(l+1)] -= 1
        return tuple((j,h) for j,h in e.items() if h)

    def paths(rho, tau):
        sums = tuple(accumulate(tau))
        levels = [trim(rho[:i], sum(rho[:i])-sums[i-1]) for i in range(1,5)]
        levels.insert(0, ((),))
        mult = Counter()
        def visit(i, a, factors):
            if not i:
                mult[tuple(sorted((j,h) for j,h in factors.items() if h))] += 1
                return
            for b in levels[i-1]:
                s = strip(a, b)
                if s is not None:
                    ff = factors.copy()
                    ff.update(dict(s))
                    visit(i-1, b, ff)
        visit(4, rho, Counter())
        return mult
    return paths

def apply_factors(v, factors):
    v = v.copy()
    for j,h in factors:
        if h > 0:
            for _ in range(h):
                for i in range(len(v)-1, j-1, -1):
                    v[i] -= v[i-j]
        else:
            for _ in range(-h):
                for i in range(j, len(v)):
                    v[i] += v[i-j]
    return v

@cache
def factors_at_two(factors):
    return Fraction(prod((1-2**j)**h for j,h in factors if h > 0),
                    prod((1-2**j)**(-h) for j,h in factors if h < 0))

def run(label, mu, cols, k):
    n, w = sum(mu), len(cols)
    assert sum(cols) == n
    caps = [sum(min(h, i*k) for h in cols) for i in range(5)]
    beta = tuple(y-x for x,y in zip(caps, caps[1:]))
    I = interval(mu, beta)
    assert I[0] == beta and I[-1] == mu

    cells = [(r-j, sum(y >= j for y in mu[i+1:]))
             for i,r in enumerate(mu) for j in range(1,r+1)]
    D = sum(a+k*(l+1)-1 for a,l in cells)
    M = D//2
    hooks = [a+1+k*l for a,l in cells]

    # Every SSYT is determined by one subset of the 4k letters per column.
    # Thus each q coefficient is < B, so the digits below are exact.
    bytewidth = (4*k*w+8)//8
    B = 1 << (8*bytewidth)
    skewB, skew2 = (skew_evaluator(k,w,q) for q in (B,2))
    paths = mac_paths(k)
    A, A2, prefs = {}, {}, {r:tuple(accumulate(r)) for r in I}
    for tau in I:
        f = schur_weight(cols, tau, k, skewB)
        raw = f.to_bytes(max(1,(f.bit_length()+7)//8), 'little')
        digs = [int.from_bytes(raw[i:i+bytewidth],'little')
                for i in range(0,len(raw),bytewidth)]
        v = (digs+[0]*(M+1))[:M+1]
        z = Fraction(schur_weight(cols, tau, k, skew2))
        for rho, old in A.items():
            if not sub(prefs[tau],prefs[rho]):
                continue
            for fac, mult in paths(rho,tau).items():
                t = apply_factors(old, fac)
                v = [x-mult*y for x,y in zip(v,t)]
                z -= mult*factors_at_two(fac)*A2[rho]
        A[tau], A2[tau] = v, z

    hfac = Counter(hooks)
    hfac[1] -= n
    low = apply_factors(A[mu], tuple((j,h) for j,h in hfac.items() if h))
    full = low + (low[::-1] if D%2 else low[-2::-1])
    at2 = A2[mu]*prod(2**h-1 for h in hooks)
    check = 0
    for x in reversed(full):
        check = 2*check+x
    assert len(full) == D+1 and check == at2, (label, k, "q=2 mismatch")
    nz = [i for i,x in enumerate(full) if x]
    neg = [(i,x) for i,x in enumerate(low) if x < 0]
    start = nz[0] if nz else None
    print(label, "k",k,"interval",len(I),"D",D,
          "support",(start,nz[-1]) if nz else None,
          "initial",full[start:start+4] if nz else [],
          "holes",nz[-1]-start+1-len(nz) if nz else 0,
          "midpoint_decreases",sum(y<x for x,y in zip(low,low[1:])),
          "neg",neg[:2],"positive_entries",sum(x>0 for x in full),flush=True)

for m in range(5,11):
    for k in (m,m+1):
        run("A:m="+str(m), (3*m-1,4,2,1), (m+2,)*3, k)
for k in range(2,13):
    run("B", (4*k-1,3*k-1,2*k+1,k), (4*k-1,3*k,2*k,k), k)
```
