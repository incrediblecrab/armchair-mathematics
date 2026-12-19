```python
from collections import defaultdict
from functools import cache
from itertools import permutations
from math import comb

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def add(dst, src, shift=0, scale=1):
    if not scale:
        return
    if len(dst) < len(src) + shift:
        dst.extend([0] * (len(src) + shift - len(dst)))
    for i, x in enumerate(src, shift):
        dst[i] += scale * x

def mul_bin(p, m):
    # Multiply by 1-t^m.
    out = p + [0] * m
    for i, x in enumerate(p, m):
        out[i] -= x
    return out

def div_bin(p, m):
    # Divide by 1-t^m, checking the entire remainder.
    assert len(p) > m
    w = p[:]
    for i in range(m, len(w)):
        w[i] += w[i-m]
    assert not any(w[-m:]), ("inexact division", m, w[-m:])
    return w[:-m]

def collect(terms):
    # Each tuple e encodes the rational function prod_m (1-t^m)^e[m].
    common = tuple(map(min, zip(*terms)))
    total = []
    for e in terms:
        p = [1]
        for m, (a, b) in enumerate(zip(e, common)):
            for _ in range(a-b):
                p = mul_bin(p, m)
        add(total, p)
    trim(total)
    for m, a in enumerate(common):
        for _ in range(a):
            total = mul_bin(total, m)
    for m, a in enumerate(common):
        for _ in range(-a):
            total = div_bin(total, m)
    return total

@cache
def kernel(A, B):
    w = defaultdict(int)
    for j in range(min(A, B) + 1):
        indices = (A-j, B-j, j)
        h = sum(i > 0 for i in indices)
        shift = sum(indices) - h
        for s in range(h+1):
            w[shift+s] += (-1)**(h-s) * comb(h, s)
    return tuple((d, v) for d, v in sorted(w.items()) if v)

def run(r, k):
    L, S = 2*r+1, r-1
    n = L+S
    lam = (L, S)
    width = k*L+3

    def hooks(shape, i, j):
        a = shape[i]-j
        leg = sum(w >= j for w in shape[i+1:])
        return k*a+leg+1, k*(a+1)+leg

    @cache
    def branch(hi, lo):
        # psi_{hi/lo}: for old boxes in changed rows outside changed
        # columns, multiply b_lo/b_hi, where b=(1-t^c)/(1-t^c').
        e = [0]*width
        changed_cols = {j for u, v in zip(hi, lo) for j in range(v+1, u+1)}
        for i in range(2):
            if hi[i] == lo[i]:
                continue
            for j in range(1, lo[i]+1):
                if j in changed_cols:
                    continue
                c0, d0 = hooks(lo, i, j)
                c1, d1 = hooks(hi, i, j)
                e[c0] += 1
                e[d1] += 1
                e[d0] -= 1
                e[c1] -= 1
        return tuple(e)

    norm = [0]*width
    norm[1] = -n
    for i, u in enumerate(lam):
        for j in range(1, u+1):
            norm[hooks(lam, i, j)[0]] += 1

    chains = defaultdict(list)
    for u in range(S, L+1):
        for v in range(S+1):
            mid = (u, v)
            top = branch(lam, mid)
            for x in range(v, u+1):
                alpha = (x, u+v-x, n-u-v)
                if alpha[0] >= alpha[1] >= alpha[2]:
                    bot = branch(mid, (x, 0))
                    chains[alpha].append(tuple(a+b+c for a,b,c in zip(norm, top, bot)))

    F = {}
    principal = []
    for weight, terms in chains.items():
        p = collect(terms)
        for alpha in set(permutations(weight)):
            F[alpha] = p
            add(principal, p, alpha[1]+2*alpha[2])

    # Independent identity from §2.6, u=t^3: F(1,t,t^2) is a product.
    expected = [0]*S + [1]
    for i, u in enumerate(lam):
        for j in range(1, u+1):
            expected = div_bin(mul_bin(expected, k*(j-1)+3-i), 1)
    assert trim(principal) == expected, ("principal specialization", r, k)

    for mu in ((r,r,r), (r+1,r,r-1)):
        total, audit = [], []
        for alpha, p in sorted(F.items()):
            A, B = alpha[0]-mu[0], mu[2]-alpha[2]
            if min(A, B) < 0:
                continue
            w = kernel(A, B)
            audit.append((alpha, p, w))
            for shift, scale in w:
                add(total, p, shift, scale)
        trim(total)
        assert sum(total) == sum(F[mu])  # At t=1 the kernel is 1.
        if not total:
            print(r, k, mu, "identically zero", flush=True)
            continue
        lo = next(i for i, c in enumerate(total) if c)
        neg = [i for i, c in enumerate(total) if c < 0]
        d = neg[0] if neg else lo
        pieces = []
        for alpha, p, w in audit:
            val = sum(c*p[d-s] for s,c in w if 0 <= d-s < len(p))
            if val:
                pieces.append((alpha, val))
        pos = sum(v for _, v in pieces if v > 0)
        minus = sum(v for _, v in pieces if v < 0)
        assert pos + minus == total[d]
        print("r,k,mu", r,k,mu, "support endpoints", (lo,len(total)-1),
              "endpoint coefficients", (total[lo],total[-1]),
              "interior zeros", total[lo:].count(0), "negative count", len(neg),
              "minimum on support", min(c for c in total if c),
              "value at 1", sum(total), "audit (d,positive,negative)", (d,pos,minus),
              flush=True)
        if neg:
            print("COUNTEREXAMPLE", lam, mu, k, d, total[d],
                  "nonzero signed monomial contributions", pieces, flush=True)

for r in (5,6,7,8):
    for k in (2,3):
        run(r,k)
```
