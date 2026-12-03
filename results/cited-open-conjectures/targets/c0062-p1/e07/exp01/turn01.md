```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate, permutations

L = (10, 5, 0)
rect = (5, 5, 5)
n = sum(L)
targets = sorted(
    [(a, b, n-a-b) for a in range(L[0]+1) for b in range(a+1)
     if 0 <= n-a-b <= b], reverse=True
)

def add(D, key, v):
    if v:
        w = D.get(key, 0) + v
        if w:
            D[key] = w
        else:
            D.pop(key, None)

def binmul(P, shift):
    a, b = shift
    D = P.copy()
    for (i, j), v in P.items():
        add(D, (i+a, j+b), -v)
    return D

def binquo(P, shift):
    a, b = shift
    Q, rem = {}, P.copy()
    I = max(i for i, j in P)-a
    J = max(j for i, j in P)-b
    for i in range(I+1):
        for j in range(J+1):
            v = rem.pop((i, j), 0)
            if v:
                Q[i, j] = v
                add(rem, (i+a, j+b), v)
    assert not rem, ("inexact bivariate division", shift)
    return Q

def chains(top, weight):
    a, b, c = weight
    for u in range(top[1], top[0]+1):
        v = a+b-u
        if top[2] <= v <= top[1] and u >= a >= v:
            yield (a, 0, 0), (u, v, 0)

def leg(shape, r, c):
    return sum(s >= c for s in shape[r+1:])

def newcols(top, low):
    return {c for r in range(3) for c in range(low[r]+1, top[r]+1)}

@lru_cache(None)
def strip(top, low):
    # Macdonald branching psi: product b_low(s)/b_top(s) on R minus C.
    E = Counter()
    cols = newcols(top, low)
    for r in range(3):
        if top[r] == low[r]:
            continue
        for c in range(1, low[r]+1):
            if c in cols:
                continue
            for shape, sign in ((low, 1), (top, -1)):
                a, l = shape[r]-c, leg(shape, r, c)
                E[a, l+1] += sign
                E[a+1, l] -= sign
    return E

hook = Counter((s-c, leg(L, r, c)+1)
               for r, s in enumerate(L) for c in range(1, s+1))

def integral_monomial(weight):
    terms, den = [], Counter()
    for low, mid in chains(L, weight):
        E = hook.copy()
        E.update(strip(mid, low))
        E.update(strip(L, mid))
        terms.append(E)
        for f, m in E.items():
            den[f] = max(den[f], -m)
    S = {}
    for E in terms:
        E.update(den)
        P = {(0, 0): 1}
        for f, m in E.items():
            assert m >= 0
            for _ in range(m):
                P = binmul(P, f)
        for key, v in P.items():
            add(S, key, v)
    for f, m in den.items():
        for _ in range(m):
            S = binquo(S, f)
    return S

def shifted_add(D, P, H, sign=1):
    for j, v in H.items():
        for (r, s), w in P.items():
            add(D, (r, s+j), sign*v*w)

def umul(P, Q):
    D = {}
    for i, v in P.items():
        for j, w in Q.items():
            add(D, i+j, v*w)
    return D

def hlmon(top, weight):
    H = {}
    for low, mid in chains(top, weight):
        P = {0: 1}
        for u, l in ((mid, low), (top, mid)):
            cols = newcols(u, l)
            for j in set(l)-{0}:
                if j not in cols and j+1 in cols:
                    P = umul(P, {0: 1, l.count(j): -1})
        for i, v in P.items():
            add(H, i, v)
    return H

J = {v: integral_monomial(v) for v in targets}
assert J[L] == integral_monomial(L)
A = {}
for v in targets:
    R = J[v].copy()
    for u, P in A.items():
        shifted_add(R, P, hlmon(u, v), -1)
    assert hlmon(v, v) == {0: 1}
    A[v] = R

def normalized(P, k):
    F = [0]*(1+max(k*i+j for i, j in P))
    for (i, j), v in P.items():
        F[k*i+j] += v
    for _ in range(n):
        F = list(accumulate(F))
        assert F.pop() == 0, ("inexact specialization division", k)
    return F

R2 = normalized(A[rect], 2)
print("rectangle k=2: coefficients through degree 12:", R2[:13], flush=True)
assert R2[:11] == [0]*10+[1]

# Independent conversion using the paper's one-sided Delta_t, eqs. (4.1)-(4.3).
def edge(m):
    return {0: 1} if m == 0 else {m: 1, m-1: -1}

@lru_cache(None)
def kernel(r, s):
    H = {}
    for b in range(min(r, s)+1):
        term = umul(umul(edge(r-b), edge(b)), edge(s-b))
        for j, v in term.items():
            add(H, j, v)
    return H

for v in targets:
    B = {}
    for u in targets:
        for w in set(permutations(u)):
            r, s = w[0]-v[0], v[2]-w[2]
            if min(r, s) >= 0:
                shifted_add(B, J[u], kernel(r, s))
    assert B == A[v], ("constant-term disagreement", v)
print("independent bivariate constant-term matches:", len(targets), flush=True)

def differences(vals):
    while vals:
        yield vals[0]
        vals = [b-a for a, b in zip(vals, vals[1:])]

def test(v):
    P = A[v]
    M = max(j for i, j in P)
    Q = max(i for i, j in P)
    imin = min(i for i, j in P)
    assert M >= n
    polys = {k: normalized(P, k) for k in range(1, M+n+1)}
    finite_pos = gaps = 0
    endpoints = set()
    actual_negative = None
    for k in range(1, M+1):
        F = polys[k]
        lo = next(i for i, w in enumerate(F) if w)
        hi = max(i for i, w in enumerate(F) if w)
        endpoints.add((lo-k*imin, hi-k*Q, F[lo], F[hi]))
        finite_pos += sum(w > 0 for w in F)
        gaps += F[lo:hi+1].count(0)
        if min(F) < 0 and actual_negative is None:
            d = next(d for d, w in enumerate(F) if w < 0)
            actual_negative = (k, d, F[d])

    def coeff(h, s, k):
        d = h*k+s
        return polys[k][d] if d < len(polys[k]) else 0

    signs = [0, 0, 0]  # positive, zero, negative
    first_bad = None
    def record(values, chamber):
        nonlocal first_bad
        for a, w in enumerate(differences(values)):
            signs[0 if w > 0 else 1 if w == 0 else 2] += 1
            if w < 0 and first_bad is None:
                first_bad = (chamber, a, w)

    for h in range(Q+1):
        for s in range(M):
            record([coeff(h, s, M+1+x) for x in range(n)], (h, s))
        dy = [list(differences([coeff(h, M+x, M+1+x+y)
                                for y in range(n-x)])) for x in range(n)]
        for b in range(n):
            record([dy[x][b] for x in range(n-b)], ("wide", h, b))
    print(v, "qmin,Q,M", (imin, Q, M), "terms,rawneg",
          (len(P), sum(w < 0 for w in P.values())),
          "finite(pos,gaps)", (finite_pos, gaps), "endpoint offsets/coefs", sorted(endpoints),
          "Newton(+,0,-)", tuple(signs), "actual negative", actual_negative,
          "negative Newton", first_bad, flush=True)
    if v == rect:
        F = polys[M]
        d = Q*M+M-n-2*M
        print("rectangle bottom q-slice [t^j]:",
              sorted((j, w) for (i, j), w in P.items() if i == imin),
              "interior checkpoint (k,d,c):", (M, d, F[d]), flush=True)
    return finite_pos, *signs

rows = [test(v) for v in [rect]+[u for u in targets if u != rect]]
print("aggregate finite positives and Newton (+,0,-):", tuple(map(sum, zip(*rows))))
```
