```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb

def mul_bin(p, h):
    out = p + [0]*h
    for i, x in enumerate(p):
        out[i+h] -= x
    return out

def div_bin(p, h):
    # Exact division by 1-t^h; check the remainder, not just a series prefix.
    p = p.copy()
    for i in range(h, len(p)):
        p[i] += p[i-h]
    assert len(p) > h and not any(p[-h:])
    return p[:-h]

def add_at(dst, p, shift=0, scale=1):
    assert 0 <= shift and shift + len(p) <= len(dst)
    for i, x in enumerate(p, shift):
        dst[i] += scale*x

@cache
def psi(outer, inner, k):
    # Exponents of (1-t^h) in prod_{R\C} b_inner(s)/b_outer(s).
    cols = {j for m, n in zip(outer, inner) for j in range(n+1, m+1)}
    e = Counter()
    for i, (m, n) in enumerate(zip(outer, inner)):
        if m == n:
            continue
        for j in range(1, n+1):
            if j in cols:
                continue
            for shape, sign in ((inner, 1), (outer, -1)):
                arm = shape[i]-j
                leg = int(i == 0 and j <= shape[1])
                e[k*arm+leg+1] += sign
                e[k*(arm+1)+leg] -= sign
    return e

def polynomial_sum(terms):
    keys = sorted(set().union(*(e.keys() for e in terms)))
    den = {h: max(0, -min(e[h] for e in terms)) for h in keys}
    total = None
    for e in terms:
        p = [1]
        for h in keys:
            for _ in range(e[h]+den[h]):
                p = mul_bin(p, h)
        if total is None:
            total = p
        else:
            assert len(total) == len(p)
            add_at(total, p)
    for h in keys:
        for _ in range(den[h]):
            total = div_bin(total, h)
    return total

def test(r, k):
    lam = (2*r, r)
    norm = Counter({1: -3*r})
    D = 0
    for i, row in enumerate(lam):
        for j in range(1, row+1):
            h = k*(row-j) + int(i == 0 and j <= r) + 1
            norm[h] += 1
            D += h-1

    M = {}
    for x in range(r, 2*r+1):
        for y in range(x+1):
            z = 3*r-x-y
            if not 0 <= z <= y:
                continue
            terms = []
            for u in range(r, 2*r+1):
                v = x+y-u
                if 0 <= v <= r and v <= x <= u:
                    e = norm.copy()
                    e.update(psi(lam, (u,v), k))
                    e.update(psi((u,v), (x,0), k))
                    terms.append(e)
            p = polynomial_sum(terms)
            assert len(p) == D+1
            M[x,y,z] = p

    # Check branching and normalization against the principal specialization
    # F(1,t,t^2) = t^r prod_s [k*coarm(s)+3-coleg(s)]_t.
    principal = [0]*(D+5*r+1)
    for alpha, p in M.items():
        for x,y,z in set(permutations(alpha)):
            add_at(principal, p, y+2*z)
    expected = [1]
    for i, row in enumerate(lam):
        for j in range(row):
            expected = div_bin(mul_bin(expected, k*j+3-i), 1)
    assert principal == [0]*r + expected

    A = [0]*(D+2*r+1)
    transfers = []
    for b in range(r+1):
        for a in range(r-b+1):
            for c in range(r-b+1):
                alpha = tuple(sorted((r+a+b, r-a+c, r-b-c), reverse=True))
                p = M[alpha]
                s = sum(h > 0 for h in (a,b,c))
                weights = [(a+b+c-s+j, (-1)**(s-j)*comb(s,j))
                           for j in range(s+1)]
                for shift, scale in weights:
                    add_at(A, p, shift, scale)
                transfers.append(((a,b,c), p, weights))

    # Independently extract the same HL coefficient via Schur coefficients
    # and the rectangular A2 Kostka-Foulkes polynomial.
    B = [0]*len(A)
    delta = (2,1,0)
    for nu in M:
        S = [0]*(D+1)
        for perm in permutations(range(3)):
            alpha = tuple(sorted((nu[i]+delta[i]-delta[perm[i]] for i in range(3)),
                                 reverse=True))
            if alpha in M:
                inv = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1,3))
                add_at(S, M[alpha], scale=(-1)**inv)
        u, v = nu[0]-nu[1], nu[1]-nu[2]
        for j in range(max(u,v), u+v+1):
            add_at(B, S, j)
    assert A == B

    support = [i for i,x in enumerate(A) if x]
    lo, hi = support[0], support[-1]
    neg = [i for i in support if A[i] < 0]
    print(f"r={r} k={k}: support={lo}..{hi} gaps={hi-lo+1-len(support)} "
          f"endpoints={(A[lo],A[hi])} min_on_interval={min(A[lo:hi+1])} "
          f"negative_count={len(neg)} sum={sum(A)}", flush=True)
    if neg or (r,k) == (5,2):
        d = neg[0] if neg else lo
        groups = [[0,0] for _ in range(r+1)]
        for (a,b,c), p, weights in transfers:
            val = sum(scale*p[d-shift] for shift,scale in weights if 0 <= d-shift < len(p))
            groups[b][int(val < 0)] += val
        assert sum(pos+minus for pos,minus in groups) == A[d]
        print(f"  d={d}: (positive,negative) transfer subtotals by b=0..{r}: "
              f"{groups}; total={A[d]}", flush=True)

for r in range(5,10):
    for k in (2,3,4):
        test(r,k)
```
