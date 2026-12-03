```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations, product

delta = (3, 2, 1, 0)
perms = [(p, (-1)**sum(p[i] < p[j] for i in range(4) for j in range(i+1, 4)))
         for p in permutations(delta)]

@cache
def kostka(shape, weight):
    # The weight is sorted by symmetry. Remove the largest tableau label.
    if any(a < b for a, b in zip(accumulate(shape), accumulate(weight))):
        return 0
    if len(shape) == 1:
        return int(shape == weight)
    left = weight[-1] - shape[-1]
    if left < 0:
        return 0
    bounds = [a-b for a, b in zip(shape, shape[1:])]
    total = 0
    for ds in product(*(range(min(u, left)+1) for u in bounds[:-1])):
        last = left - sum(ds)
        if 0 <= last <= bounds[-1]:
            sub = tuple(a-d for a, d in zip(shape, ds+(last,)))
            total += kostka(sub, weight[:-1])
    return total

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def divide_exact(a, denominator):
    den = sorted((j, v) for j, v in denominator.items() if v)
    h, lead = den[-1]
    assert abs(lead) == 1
    trim(a)
    out = [0]*max(0, len(a)-h)
    for shift in range(len(out)-1, -1, -1):
        v = a[h+shift]*lead
        out[shift] = v
        if v:
            for j, c in den:
                a[shift+j] -= v*c
    assert not any(a), "nonzero polynomial remainder"
    return trim(out)

def run(L, k):
    mu = (3*L, 2*L, L, 0)
    lam = (3*L-2, 2*L-1, L+1, 2)
    interval = []
    for a,b,c in product(range(3), range(4), range(3)):
        eta = (3*L-a, 2*L+a-b, L+b-c, c)
        if all(x >= y for x,y in zip(eta, eta[1:])):
            interval.append(eta)
    interval.sort(reverse=True)
    assert (interval[0], interval[-1]) == (mu, lam)
    pref = {v: tuple(accumulate(v)) for v in interval}
    E = {v: Counter(x+k*d for x,d in zip(v,delta)) for v in interval}

    # Seed with the full cell product, so every triangular solve is in Z[q].
    cell = [1]
    for i, row in enumerate(mu):
        for j in range(1, row+1):
            h = row-j + k*(1+sum(up >= j for up in mu[i+1:]))
            nxt = [0]*(len(cell)+h-1)
            for s in range(h):
                for d,v in enumerate(cell):
                    nxt[d+s] += v
            cell = nxt

    F = {}
    for eta in interval:
        terms = []
        for p,sgn in perms:
            b = tuple(x+d-y for x,d,y in zip(eta,delta,p))
            if min(b) >= 0:
                terms.append((tuple(sorted(b,reverse=True)), sgn,
                              tuple(x+k*y for x,y in zip(b,p))))
        rhs = []
        for nu in (*F, eta):
            if any(x < y for x,y in zip(pref[nu],pref[eta])):
                continue
            entry = Counter()
            for wt,sgn,exps in terms:
                v = sgn*kostka(nu,wt)
                if v:
                    for e in exps:
                        entry[e] += v
            if nu == eta:
                assert entry == E[eta], (L,k,eta,entry,E[eta])
                continue
            for e,m in entry.items():
                if m and F[nu]:
                    size = e+len(F[nu])
                    if size > len(rhs):
                        rhs.extend([0]*(size-len(rhs)))
                    for d,v in enumerate(F[nu]):
                        rhs[d+e] += m*v
        if eta == mu:
            F[eta] = cell
        else:
            den = E[mu].copy()
            den.subtract(E[eta])
            F[eta] = divide_exact(rhs, den)

    f = F[lam]
    if not f:
        print((L,k), "identically zero", flush=True)
        return
    lo = next(i for i,v in enumerate(f) if v)
    neg = [(i,v) for i,v in enumerate(f) if v < 0]
    print(dict(L=L, k=k, interval=len(interval), support_bounds=(lo,len(f)-1),
               internal_zeros=f[lo:].count(0), negative_count=len(neg),
               first_negative=next(iter(neg),None), min_on_span=min(f[lo:]),
               low_edge=f[lo:lo+4], value_at_one=sum(f),
               reciprocal=(f+[0]*(len(cell)-len(f)) ==
                           (f+[0]*(len(cell)-len(f)))[::-1])), flush=True)

for L in range(3,8):
    for k in (2,3):
        run(L,k)
```
