```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import accumulate
from math import comb, prod
import gzip, json, os, tempfile, time
import numpy as np

start = time.monotonic()
work = tempfile.mkdtemp(prefix="macdonald_rays_")
print("Work directory:", work, flush=True)

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((v,) + tail for v in range(1, min(n, cap) + 1)
                 for tail in parts(n-v, v))

def vertical(top, bottom):
    return len(bottom) <= len(top) and all(
        x - (bottom[i] if i < len(bottom) else 0) in (0, 1)
        for i, x in enumerate(top))

def dominates(x, y):
    return all(a >= b for a, b in zip(accumulate(x + (0,)*len(y)),
                                       accumulate(y + (0,)*len(x))))

@cache
def col(x, j):
    return sum(v >= j for v in x)

@cache
def cfac(x):
    return Counter((w-j, col(x,j)-i) for i,w in enumerate(x)
                   for j in range(1,w+1))

@cache
def mac_pieri(top, bot):
    # Macdonald's vertical-strip psi': product of b_top/b_bot on C minus R.
    touched = {w for i,w in enumerate(top) if i >= len(bot) or w != bot[i]}
    f = Counter()
    for i,w in enumerate(bot):
        if top[i] != w:
            continue
        for j in touched:
            if j <= w:
                a = w-j
                l, m = col(top,j)-i-1, col(bot,j)-i-1
                f[a,l+1] += 1
                f[a+1,l] -= 1
                f[a,m+1] -= 1
                f[a+1,m] += 1
    return f

@cache
def hl_pieri(top, bot):
    f = Counter()
    for j in set(top):
        m, s = top.count(j), col(top,j)-col(bot,j)
        assert 0 <= s <= m
        for e in range(s):
            f[0,m-e] += 1
            f[0,e+1] -= 1
    return f

def prefactor(lam, source, pieri):
    f = cfac(lam).copy()
    f.subtract(cfac(source))
    f.update(pieri)
    return {key:v for key,v in f.items() if v}

one = np.array([[1]], dtype=object)

def times_binom(P, a, b):
    r,s = P.shape
    Q = np.zeros((r+a,s+b), dtype=object)
    Q[:r,:s] = P
    Q[a:,b:] -= P
    return Q

def trim(P):
    r, s = np.nonzero(P)
    return P[:max(r)+1,:max(s)+1] if len(r) else np.zeros((1,1), dtype=object)

def divide_binom(P, a, b):
    if P.shape == (1,1) and P[0,0] == 0:
        return P
    r,s = P.shape[0]-a,P.shape[1]-b
    assert min(r,s) > 0 and a+b > 0
    Q = P[:r,:s].copy()
    x,y = a,b
    while x < r and y < s:
        Q[x:,y:] += Q[:r-x,:s-y].copy()
        x,y = 2*x,2*y
    assert np.array_equal(times_binom(Q,a,b), P), ("inexact division", a,b)
    return Q

def combine(terms):
    den = Counter()
    for _,_,f in terms:
        for key,v in f.items():
            den[key] = max(den[key], -v)
    pieces = []
    for sign,P,f in terms:
        ex = den.copy()
        ex.update(f)
        for (a,b),v in ex.items():
            assert v >= 0
            for _ in range(v):
                P = times_binom(P,a,b)
        pieces.append((sign,P))
    N = np.zeros(tuple(max(P.shape[i] for _,P in pieces) for i in (0,1)),
                 dtype=object)
    for sign,P in pieces:
        r,s = P.shape
        N[:r,:s] += P if sign == 1 else -P
    N = trim(N)
    for (a,b),v in den.items():
        for _ in range(v):
            N = divide_binom(N,a,b)
    return N

@cache
def hl_principal(mu, t=3, u=5):
    l = len(mu)
    num = t**(sum(i*w for i,w in enumerate(mu))-comb(l,2))
    num *= prod(t**i-u for i in range(l))
    den = prod(1-t**r for m in Counter(mu).values() for r in range(1,m+1))
    return Fraction(num, den)

B = {(): {(): one}}
records = []
for n in range(1,11):
    pn = parts(n,n)  # increasing lexicographic order, a dominance extension
    pairs = rays = nz = 0
    for lam in pn:
        r = len(lam)
        nu = tuple(w-1 for w in lam if w>1)
        terms = defaultdict(list)
        for eta,P in B[nu].items():
            for mu in pn:
                if vertical(mu,eta):
                    f = prefactor(lam,nu,hl_pieri(mu,eta))
                    terms[mu].append((1,P,f))
        # Isolate the top shape lam in e_r P_nu. Its Pieri coefficient is 1.
        for rho in pn:
            if rho == lam:
                break
            if vertical(rho,nu):
                f = prefactor(lam,rho,mac_pieri(rho,nu))
                for mu,P in B[rho].items():
                    terms[mu].append((-1,P,f))
        B[lam] = {}
        value = Fraction(0)
        for mu,ts in terms.items():
            P = combine(ts)
            if not np.any(P):
                continue
            assert dominates(lam,mu)
            B[lam][mu] = P
            coefficients = [[int(i),int(j),int(P[i,j])]
                            for i,j in zip(*np.nonzero(P))]
            value += hl_principal(mu)*sum(v*2**i*3**j for i,j,v in coefficients)
            if mu == lam:
                diagonal = one
                for a,b in cfac(lam).elements():
                    diagonal = times_binom(diagonal,a,b)
                assert np.array_equal(P,diagonal)
            else:
                assert not np.any(P[0])
                records.append([lam,mu,coefficients])
                pairs += 1
                rays += 11*(P.shape[0]-1)
                nz += len(coefficients)
        assert set(B[lam]) == {mu for mu in pn if dominates(lam,mu)}
        # Independent check of the whole row using §2.6, q=2,t=3,u=5.
        assert value == prod(3**i-5*2**j for i,w in enumerate(lam) for j in range(w))
    print("n", n, "strict pairs", pairs, "rays", rays, "B monomials", nz,
          "elapsed", round(time.monotonic()-start,1), flush=True)

path = os.path.join(work,"strict_B.json.gz")
with gzip.open(path,"wt",encoding="ascii") as out:
    json.dump(records,out,separators=(",",":"))
print("Exact B data:",path,"pairs:",len(records),"bytes:",os.path.getsize(path))
```
