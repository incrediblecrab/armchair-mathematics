```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import prod
from time import monotonic

def splits(s, cap):
    for a in range(min(s, cap) + 1):
        for b in range(max(0, s-a-cap), min(cap, s-a) + 1):
            yield a, b, s-a-b

def det_engine(k):
    # Every unsigned determinant term counts at most 2^(9k) choices at q=1.
    width = (9*k + 12)//8
    bits = 8*width
    G = [1]
    for m in range(1, k+1):
        G = [1] + [G[j] + (G[j-1] << (bits*(m-j)))
                   for j in range(1, m)] + [1]
    perms = [(p, (-1)**sum(p[i] > p[j] for i in range(3)
                            for j in range(i+1, 3)))
             for p in permutations(range(3))]

    @cache
    def gaussian_product(js):
        return prod(G[j] for j in js)

    def monomial(cols, nu):
        x, y, z = nu
        total = 0
        for p, sign in perms:
            rs = tuple(cols[i] + p[i] - i for i in range(3))
            weights = Counter()
            for deficit in splits(3*k-x, k):
                xs = tuple(k-v for v in deficit)
                for zs in splits(z, k):
                    ys = tuple(r-a-c for r,a,c in zip(rs,xs,zs))
                    if min(ys) < 0 or max(ys) > k:
                        continue
                    assert sum(ys) == y
                    js = xs + ys + zs
                    shift = sum(j*(j-1)//2 for j in js)
                    small = tuple(sorted(min(j,k-j) for j in js if 0 < j < k))
                    weights[shift, small] += 1
            total += sign * sum((v*gaussian_product(js)) << (bits*d)
                                for (d,js),v in weights.items())
        assert total >= 0
        size = (total.bit_length()+bits-1)//bits
        raw = total.to_bytes(width*size, "little")
        return [int.from_bytes(raw[i:i+width], "little")
                for i in range(0,len(raw),width)]
    return monomial

def leg(shape, row, col):
    return sum(v >= col for v in shape[row+1:])

@cache
def strip(k, outer, inner):
    # Exponent multiplicities of (1-q^j) in Bhattacharya (22).
    f = Counter()
    for i, length in enumerate(inner):
        if length == outer[i]:
            continue
        for c in range(1,length+1):
            l = leg(inner,i,c)
            if l != leg(outer,i,c):
                continue
            a, A = length-c, outer[i]-c
            f[a+k*(l+1)] += 1
            f[A+1+k*l] += 1
            f[a+1+k*l] -= 1
            f[A+k*(l+1)] -= 1
    return tuple(sorted((e,v) for e,v in f.items() if v))

@cache
def transition(k, sigma, nu):
    # The intermediate shape (u,v) contains exactly the 1s and 2s.
    a,b,c = sigma
    x,y,z = nu
    terms = Counter()
    for u in range(max(x,b),a+1):
        v = x+y-u
        if not (b >= v >= c and x >= v):
            continue
        mid = (u,v,0)
        f = Counter(dict(strip(k,sigma,mid)))
        f.update(dict(strip(k,mid,(x,0,0))))
        terms[tuple(sorted((e,m) for e,m in f.items() if m))] += 1
    return tuple(terms.items())

def times_ratio(values, factors):
    v = values.copy()
    n = len(v)
    for e,m in factors:
        for _ in range(max(m,0)):
            v[e:] = [a-b for a,b in zip(v[e:],v)]
        for _ in range(max(-m,0)):
            for i in range(e,n):
                v[i] += v[i-e]
    return v

def at_one(factors):
    assert sum(m for _,m in factors) == 0
    return Fraction(prod(e**m for e,m in factors if m>0),
                    prod(e**(-m) for e,m in factors if m<0))

def extract(k, mu, cols, beta, monomial, tag, param):
    n = sum(mu)
    hooks = [r-j+1+k*leg(mu,i,j)
             for i,r in enumerate(mu) for j in range(1,r+1)]
    D = sum(e-1 for e in hooks) + (k-1)*n
    size = D+4
    interval = [(a,n-a-c,c)
                for a in range(beta[0],mu[0]-1,-1)
                for c in range(beta[2],mu[2]+1)
                if a >= n-a-c >= c]
    assert interval[-1] == mu and interval[0] == beta
    assert len(interval) == {"rect":6,"pert":5,"ext":9}[tag]
    eliminated = {}
    at1 = {}
    for nu in interval:
        raw = monomial(cols,nu)
        if tag == "rect" and nu == beta:
            assert raw == [0]*(3*k*(k-1)) + [1]
        assert len(raw) <= size
        v = raw + [0]*(size-len(raw))
        v1 = Fraction(sum(raw))
        for sigma,w in eliminated.items():
            for factors,mult in transition(k,sigma,nu):
                term = times_ratio(w,factors)
                v = [a-mult*b for a,b in zip(v,term)]
                v1 -= at1[sigma]*mult*at_one(factors)
        eliminated[nu] = v
        at1[nu] = v1
    hf = Counter(hooks)
    hf[1] -= n
    ans = times_ratio(eliminated[mu],sorted((e,m) for e,m in hf.items() if m))
    assert ans[D+1:] == [0,0,0]
    ans = ans[:D+1]
    assert ans == ans[::-1] and sum(ans) == at1[mu]*prod(hooks)
    if tag != "ext":
        assert not any(ans[:k*(k-1)//2])
    nonzero = [i for i,a in enumerate(ans) if a]
    negative = [(i,a) for i,a in enumerate(ans) if a<0]
    if negative:
        print("NEGATIVE",tag,param,mu,cols,k,negative[0],flush=True)
    lo = nonzero[0] if nonzero else None
    gaps = nonzero[-1]-lo+1-len(nonzero) if nonzero else 0
    drops = sum(ans[i]>ans[i+1] for i in range(D//2))
    print(tag,param,"D",D,"first",lo,"head",ans[lo:lo+4] if nonzero else [],
          "gaps",gaps,"drops",drops,"neg",len(negative),flush=True)
    if param==3:
        print("at q=1:",sum(ans),flush=True)
    return Counter(cases=1, positive=sum(a>0 for a in ans),
                   zero=ans.count(0), negative=len(negative), gaps=gaps,
                   drops=drops, identically_zero=int(not nonzero))

start = monotonic()
stats = defaultdict(Counter)
for k in range(3,22):
    mono = det_engine(k)
    if k <= 12:
        mu = (3*k-1,3*k-2,3)
        for tag,cols,beta in [
            ("rect",(2*k,)*3,(3*k,3*k,0)),
            ("pert",(2*k+1,2*k,2*k-1),(3*k,3*k-1,1))]:
            stats[tag].update(extract(k,mu,cols,beta,mono,tag,k))
    if k >= 4:
        h = k-1
        stats["ext"].update(extract(k,(3*h+1,3*h-3,2),(2*h,)*3,
                                    (3*h+3,3*h-3,0),mono,"ext",h))
    strip.cache_clear()
    transition.cache_clear()
print("TOTALS",dict(stats),"seconds",round(monotonic()-start,2))
```
