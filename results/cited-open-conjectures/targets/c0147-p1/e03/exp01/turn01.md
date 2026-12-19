```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import prod

def partitions(n, cap, length):
    if not n:
        yield ()
    elif length:
        for a in range(min(n, cap), (n + length - 1) // length - 1, -1):
            for tail in partitions(n-a, a, length-1):
                yield (a,) + tail

def dominates(p, w):
    return all(sum(p[:i]) >= sum(w[:i]) for i in range(1, len(w)+1))

@cache
def strips(p):
    groups = defaultdict(list)
    for v in product(*(range(lo, hi+1) for hi, lo in zip(p, p[1:]+(0,)))):
        removed = sum(p)-sum(v)
        if not removed:
            continue
        changed_cols = {j for a, b in zip(p, v) for j in range(b+1, a+1)}
        cells = []
        for i, (a, b) in enumerate(zip(p, v)):
            if a != b:
                for j in range(1, b+1):
                    if j not in changed_cols:
                        cells.append((b-j, a-j, sum(z >= j for z in v[i+1:])))
        groups[removed].append((tuple(z for z in v if z), tuple(cells)))
    return groups

@cache
def weight(cells, k):
    counts = Counter()
    for a, A, l in cells:
        counts[a+k*(l+1)] += 1
        counts[A+1+k*l] += 1
        counts[a+1+k*l] -= 1
        counts[A+k*(l+1)] -= 1
    return tuple((e,c) for e,c in counts.items() if c)

def apply_factors(v, factors):
    v = v.copy()
    for e, c in factors:
        if c > 0:
            for _ in range(c):
                for i in range(len(v)-1, e-1, -1):
                    v[i] -= v[i-e]
        else:
            for _ in range(-c):
                for i in range(e, len(v)):
                    v[i] += v[i-e]
    return v

delta = (4,3,2,1,0)
perms = [(p, (-1)**sum(p[i] < p[j] for i in range(5) for j in range(i+1,5)))
         for p in permutations(delta)]

def alternant_rows(targets):
    allowed = set(targets)
    rows = {}
    for w in targets:
        ex = [a+b for a,b in zip(w+(0,)*(5-len(w)), delta)]
        row = Counter()
        for p,sgn in perms:
            v = [a-b for a,b in zip(ex,p)]
            if min(v) >= 0:
                u = tuple(sorted((a for a in v if a), reverse=True))
                if u in allowed:
                    row[u] += sgn
        rows[w] = [(u,c) for u,c in row.items() if c]
    return rows

def schur_at_geometric(w, t):
    w = w+(0,)*(5-len(w))
    num = prod(t**(w[i]-w[j]+j-i)-1 for i in range(5) for j in range(i+1,5))
    den = prod(t**(j-i)-1 for i in range(5) for j in range(i+1,5))
    assert num % den == 0
    return t**sum(i*a for i,a in enumerate(w)) * (num//den)

def run(r, k, targets, rows):
    mu = (r,4,2,1)
    n = sum(mu)
    hooks = [a-j+k*(1+sum(b >= j for b in mu[i+1:]))
             for i,a in enumerate(mu) for j in range(1,a+1)]
    D = sum(e-1 for e in hooks)
    L = D//2+1
    one = [1]+[0]*(L-1)
    zero = [0]*L

    @cache
    def mon(p,w):
        if p == w:
            return one
        if not dominates(p,w):
            return zero
        h, rest = w[0], w[1:]
        out = zero.copy()
        for v,cells in strips(p).get(h,()):
            if len(v) > len(rest) or not dominates(v,rest):
                continue
            term = apply_factors(mon(v,rest), weight(cells,k))
            for i,a in enumerate(term):
                out[i] += a
        return out

    factors = Counter(hooks)
    factors[1] -= n
    factors = tuple((e,c) for e,c in factors.items() if c)
    M = {w:apply_factors(mon(mu,w), factors) for w in targets}
    mon.cache_clear()
    focus = (r-2,4,3,1,1)
    counts = Counter()
    evaluation = 0
    witness = None
    t = 2**k
    for w in targets:
        lo = zero.copy()
        for u,c in rows[w]:
            for i,a in enumerate(M[u]):
                lo[i] += c*a
        if w == mu:
            assert lo == apply_factors(one, factors)
        full = lo + (lo[::-1] if D%2 else lo[-2::-1])
        assert len(full) == D+1
        evaluation += sum(a << i for i,a in enumerate(full))*schur_at_geometric(w,t)
        counts["polys"] += 1
        counts["half"] += L
        counts["positive"] += sum(a > 0 for a in full)
        counts["zero"] += full.count(0)
        counts["negative"] += sum(a < 0 for a in full)
        counts["identically_zero"] += not any(lo)
        counts["half_decreases"] += sum(a > b for a,b in zip(lo,lo[1:]))
        supp = [i for i,a in enumerate(full) if a]
        if supp:
            counts["gapped"] += supp[-1]-supp[0]+1 != len(supp)
        if min(lo) < 0 and witness is None:
            d = next(i for i,a in enumerate(lo) if a < 0)
            witness = (mu,w,k,d,lo[d])
        if w == focus:
            if supp:
                d = supp[0]
                pos = sum(c*M[u][d] for u,c in rows[w] if c>0)
                neg = sum(-c*M[u][d] for u,c in rows[w] if c<0)
                detail = (d, supp[-1], pos, neg, lo[d], lo[-1], sum(full))
            else:
                detail = "zero polynomial"
    # Macdonald principal specialization, after (1.1), at q=2 and X=(1,t,...,t^4).
    expected = prod(2**j*t**5-t**i for i,a in enumerate(mu) for j in range(a))
    assert evaluation == expected, ("principal specialization failed", r,k)
    return counts, detail, witness

total = Counter()
print("focus columns: first/last supported degrees, grouped positive/negative masses at first, first coefficient, midpoint coefficient, N(1)", flush=True)
for r in range(6,13):
    mu = (r,4,2,1)
    targets = [w for w in partitions(sum(mu),r,5) if dominates(mu,w)]
    rows = alternant_rows(targets)
    subtotal = Counter()
    for k in range(2,7):
        counts, detail, witness = run(r,k,targets,rows)
        subtotal.update(counts)
        if r == 6 or k == 2:
            print("focus",r,k,detail,flush=True)
        if witness:
            print("NEGATIVE",witness,flush=True)
    total.update(subtotal)
    print("r",r,"targets",len(targets),dict(subtotal),flush=True)
print("TOTAL",dict(total))
```
