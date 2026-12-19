```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def parts(n, cap=10):
    if n == 0:
        return ((),)
    return tuple((i,) + b for i in range(min(n, cap), 0, -1)
                 for b in parts(n-i, i))

@cache
def strips(a):
    if not a:
        return ((),)
    return tuple(tuple(i for i in h if i)
                 for h in product(*(range(lo, hi+1)
                                    for lo, hi in zip(a[1:] + (0,), a))))

@cache
def dominates(a, b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, len(b)+1))

@cache
def kostka(a, b):
    if not b:
        return int(not a)
    if not dominates(a, b):
        return 0
    return sum(kostka(h, b[1:]) for h in strips(a)
               if sum(h) == sum(a)-b[0])

def vertical(b, s):
    return len(b) <= len(s) and all(
        v - (b[i] if i < len(b) else 0) in (0, 1)
        for i, v in enumerate(s))

def H(a, k):
    return sum(v*(v-1)//2 + k*(i+1)*v - v for i, v in enumerate(a))

target = (3, 2, 2, 2, 1)
sigmas = (target,) + tuple(s for s in parts(10) if s != target)
tails = tuple(h for h in strips((8, 4, 3, 1)) if 8 <= sum(h) <= 10)
assert [h for h in tails if sum(h) == 8] == [(4, 3, 1)]
print("tail counts at sizes 10,9,8:", [sum(sum(h)==n for h in tails)
                                       for n in (10,9,8)], flush=True)

def scan(k):
    # Evaluate at a radix wider than twice every possible final coefficient.
    # (2.5) gives l1 <= 2^n n! per monomial, and the alternant uses <= 11!
    # monomials. Division by (1-q)^n costs at most the binomial below.
    bound = (2**32 * factorial(32) * factorial(11)
             * comb(H((24,4,3,1), k)+31, 31))
    width = ((2*bound).bit_length()+7)//8
    B = 1 << (8*width)
    limit = 24+4*k
    divs = {r: tuple(d for d in range(2, r+1) if r%d == 0)
            for r in range(1, limit+1)}
    phi = {}
    for r in range(2, limit+1):
        phi[r], rem = divmod(B**r-1, (B-1)*prod(phi[d] for d in divs[r] if d<r))
        assert not rem

    @cache
    def cell(a, i, j):
        leg = sum(v > j for v in a[i+1:])
        arm = a[i]-1-j
        return arm+k*(leg+1), arm+1+k*leg

    @cache
    def L(a):
        v = Counter()
        for i, row in enumerate(a):
            for j in range(row):
                v.update(divs[cell(a,i,j)[0]])
        return v

    @cache
    def weight(a, h):
        # Cyclotomic exponents of (L_a/L_h) psi_{a/h}.
        w = L(a).copy()
        w.subtract(L(h))
        hp = h + (0,)*(len(a)-len(h))
        cols = {j for i,r in enumerate(a) for j in range(hp[i], r)}
        for i, r in enumerate(h):
            if r == a[i]:
                continue
            for j in range(r):
                if j not in cols:
                    ah, dh = cell(h,i,j)
                    aa, da = cell(a,i,j)
                    w.update(divs[ah]); w.update(divs[da])
                    w.subtract(divs[dh]); w.subtract(divs[aa])
        return w

    def val(w):
        return prod(phi[d]**e for d,e in w.items() if e)

    def common_weights(a, hs):
        ws = [weight(a,h) for h in hs]
        keys = set().union(*(w.keys() for w in ws))
        common = Counter({d:min(w[d] for w in ws) for d in keys})
        return val(+common), val(-common), [val(w-common) for w in ws]

    def finish(x, u, d):
        # The common numerator and denominator are coprime as polynomials;
        # integrality of the normalized answer implies d(q) divides x(q).
        if x == 0:
            return 0
        y, rem = divmod(x, d)
        assert not rem, "nonintegral normalized branching sum"
        return y*u

    @cache
    def mon(a):
        if not a:
            return {():1}
        n = sum(a)
        bs = [b for b in parts(n) if dominates(a,b)]
        out = {}
        for r in sorted({b[0] for b in bs}):
            hs = [h for h in strips(a) if sum(h)==n-r]
            u,d,gs = common_weights(a,hs)
            ms = [mon(h) for h in hs]
            for b in bs:
                if b[0] == r:
                    out[b] = finish(sum(g*m.get(b[1:],0) for g,m in zip(gs,ms)),u,d)
        assert out[a] == val(L(a))
        return out

    def schur(a):
        m = mon(a)
        out = {}
        for b in parts(sum(a)):
            if b in m:
                out[b] = m[b] - sum(x*kostka(c,b) for c,x in out.items() if x)
        return out

    E = {}
    for h in tails:
        v = schur(h)
        sign = (-1)**(10-sum(h))
        E[h] = {s:sign*sum(x for b,x in v.items() if vertical(b,s)) for s in sigmas}

    def unpack(x,h):
        raw = x.to_bytes((h+1)*width, "little", signed=True)
        carry = 0
        out = []
        for i in range(0,len(raw),width):
            z = int.from_bytes(raw[i:i+width], "little") + carry
            carry = int(z >= B//2)
            out.append(z-carry*B)
        assert max(map(abs,out)) <= bound
        assert out == out[::-1], "reciprocity failed"
        return out

    tally = Counter()
    latest = (-1,)
    target_onsets = []
    for N in range(8,25):
        a = (N,4,3,1)
        assert set(tails) == {h for h in strips(a) if 8<=sum(h)<=10}
        u,d,gs = common_weights(a,tails)
        hdeg = H(a,k)
        for s in sigmas:
            if s[0] > N-2:
                continue
            x = finish(sum(g*E[h][s] for g,h in zip(gs,tails)),u,d)
            tally["polys"] += 1
            if not x:
                tally["zero_polys"] += 1
                tally["zero_entries"] += hdeg+1
                if s == target:
                    target_onsets.append(None)
                continue
            v = unpack(x,hdeg)
            pos = sum(t>0 for t in v)
            neg = sum(t<0 for t in v)
            lo = next(i for i,t in enumerate(v) if t)
            hi = hdeg-lo
            tally["positive_entries"] += pos
            tally["negative_entries"] += neg
            tally["zero_entries"] += len(v)-pos-neg
            tally["interior_zeros"] += hi-lo+1-pos-neg
            if neg and not tally["negative_polys"]:
                j = next(i for i,t in enumerate(v) if t<0)
                print("CANDIDATE mu lambda k degree coefficient:",
                      a,(N-2,)+s,k,j,v[j],flush=True)
            tally["negative_polys"] += int(bool(neg))
            if lo > latest[0]:
                latest = (lo,N,s,hi,v[lo],v[hdeg//2])
            if s == target:
                target_onsets.append(lo)
                if (N,k) in ((8,2),(24,2),(8,8),(24,8)):
                    print("target checkpoint N k H support first4 mid_degree mid_coeff:",
                          N,k,hdeg,(lo,hi),v[lo:lo+4],hdeg//2,v[hdeg//2],flush=True)
    print("k",k,dict(tally),"latest (lo,N,sigma,hi,first,mid)",latest,
          "target onsets in N order",target_onsets,flush=True)
    return tally

total = Counter()
for k in range(2,9):
    total.update(scan(k))
print("TOTAL",dict(total),flush=True)
```
