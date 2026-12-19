```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from time import monotonic

@cache
def children(lam):
    return tuple(tuple(x for x in v if x)
                 for v in product(*(range(y, x + 1)
                                    for x, y in zip(lam, lam[1:] + (0,)))))

@cache
def heights(lam):
    return tuple(sum(x >= j for x in lam)
                 for j in range(1, max(lam, default=0) + 1))

@cache
def edge(lam, nu, k):
    # Exponents of (1-t^h) in c_lam psi_{lam/nu}/c_nu.
    # In R\C the b_nu/b_lam factors replace lower hooks by upper hooks.
    col, oldcol = heights(lam), heights(nu)
    e = Counter()
    for i, x in enumerate(lam):
        y = nu[i] if i < len(nu) else 0
        for j in range(1, x + 1):
            leg = col[j-1] - i - 1
            oldleg = oldcol[j-1] - i - 1 if j <= y else -1
            upper = x > y and j <= y and leg == oldleg
            off = k if upper else 1
            e[k*(x-j) + leg + off] += 1
            if j <= y:
                e[k*(y-j) + oldleg + off] -= 1
    return tuple((h, a) for h, a in e.items() if a)

def Q(lam):
    return sum(x*(x-1)//2 for x in lam)

def times_bin(v, h):
    w = v + [0]*h
    for i, a in enumerate(v, h):
        w[i] -= a
    return w

def div_bin(v, h):
    assert len(v) > h
    w = v[:-h]
    for i in range(h, len(w)):
        w[i] += w[i-h]
    assert all(v[i] == -(w[i-h] if i >= h else 0)
               for i in range(len(w), len(v))), ("nonexact division", h)
    return w

def sum_exact(terms):
    # Clear a common denominator symbolically. Pack just the inner
    # numerator at a radix exceeding twice a proven coefficient bound.
    terms = [(s, sign, dict(e)) for (s, e), sign in terms.items() if sign]
    if not terms:
        return [0]
    hs = sorted(set().union(*(e.keys() for _, _, e in terms)))
    common = {h:min(e.get(h, 0) for _, _, e in terms) for h in hs}
    inner = [(s, sign, [(h, e.get(h, 0)-common[h]) for h in hs
                        if e.get(h, 0) > common[h]]) for s, sign, e in terms]
    bound = sum(abs(sign) << sum(a for _, a in fac) for _, sign, fac in inner)
    width = (bound.bit_length()+1+7)//8
    bits = 8*width
    D = max(s + sum(h*a for h, a in fac) for s, _, fac in inner)
    acc = 0
    for s, sign, fac in inner:
        v = sign
        for h, a in fac:
            for _ in range(a):
                v -= v << (bits*h)
        acc += v << (bits*s)
    bias = 1 << (bits-1)
    offset = int.from_bytes(bias.to_bytes(width, 'little')*(D+1), 'little')
    raw = (acc+offset).to_bytes(width*(D+1), 'little')
    v = [int.from_bytes(raw[i:i+width], 'little')-bias
         for i in range(0, len(raw), width)]
    while len(v) > 1 and not v[-1]:
        v.pop()
    if v == [0]:
        return v
    for h, a in common.items():
        for _ in range(a):
            v = times_bin(v, h)
    for h, a in common.items():
        for _ in range(-a):
            v = div_bin(v, h)
    return v

def coordinate(lam, p, s, b, k):
    n = sum(lam)
    assert n == p+s+b and p >= s >= 2
    tail = Counter(range(1, b+1))
    tail[1] -= n
    terms, pairs = Counter(), Counter()
    for kap in children(lam):
        a = n-sum(kap)
        H = a-p
        if H < 0:
            continue
        first = tail.copy()
        first.update(dict(edge(lam, kap, k)))
        for nu in children(kap):
            v = sum(nu)
            c = sum(kap)-v
            L = max(0, s-c)
            if L > H:
                continue
            assert v <= b
            pairs[a,c] += 1
            e = first.copy()
            e.update(dict(edge(kap, nu, k)))
            sign = (-1)**(b+v)
            shift = k*Q(nu)
            if L == 0:
                shift += H
            else:
                # Sum_{h=L}^H (t^h-t^{h-1})
                shift += L-1
                e[H-L+1] += 1
                sign = -sign
            terms[shift, tuple(sorted((h, a) for h, a in e.items() if a))] += sign
    return sum_exact(terms), pairs

def times_qint(v, h):
    w, run = [], 0
    for i in range(len(v)+h-1):
        if i < len(v):
            run += v[i]
        if i >= h:
            run -= v[i-h]
        w.append(run)
    return w

def equal_prefix_control(m, k):
    lam = (2*m, 2*m, m, m)
    v = [1]
    for h in range(1, 2*m+1):
        v = times_qint(v, h)
    for i in range(2):
        for j in range(1, 2*m+1):
            v = times_qint(v, k*(2*m-j)+heights(lam)[j-1]-i)
    return [0]*(k*Q((m,m))) + v

def cases():
    for m in range(5, 11):
        for k in (2, m-1, m, m+1):
            yield "deficit1", m, k, (m+1,m)+(2,)*(m-2), m, m, 2*m-3
    for m in range(3, 10):
        for r in (0,1,2):
            for k in (m,m+1):
                yield ("control","r1","r2")[r], m, k, (2*m,2*m,m,m), 2*m-r, 2*m-r, 2*m+2*r
    for m in range(4, 9):
        for k in (m-1,m,m+1):
            yield "second2", m, k, (2*m,2*m,m,m), 2*m-1, 2, 4*m-1

stats, firstneg, start = defaultdict(Counter), None, monotonic()
for label, m, k, lam, p, s, b in cases():
    v, pairs = coordinate(lam, p, s, b, k)
    if label == "control":
        assert v == equal_prefix_control(m,k)
    if label == "deficit1":
        assert {tuple(sorted(ac, reverse=True)) for ac in pairs} == {
            (m,m),(m+1,m-1),(m+1,m)}
    if label.startswith("r"):
        assert all(2*m <= sum(lam)-a-c <= b for a,c in pairs)
    lo = next(i for i, val in enumerate(v) if val)
    top = len(v)-1
    U = k*Q(lam) + s + b*(b+3)//2
    z = stats[label]
    z.update(polys=1, checked=len(v), pos=sum(x>0 for x in v),
             zero=v.count(0), neg=sum(x<0 for x in v), gaps=v[lo:].count(0),
             top_is_U=int(top==U), monic=int(v[-1]==1), low_is_1=int(v[lo]==1))
    if firstneg is None and min(v)<0:
        d = next(i for i,a in enumerate(v) if a<0)
        firstneg = (label,m,lam,p,s,b,k,d,v[d])
    print(label, m, k, "paths",sum(pairs.values()), "support ends",lo,top,
          "edge coeffs",v[lo],v[-1], "mid",v[(lo+top)//2], flush=True)
print("SUMMARY", {label:dict(z) for label,z in stats.items()})
print("FIRST NEGATIVE",firstneg,"seconds",round(monotonic()-start,2))
```
