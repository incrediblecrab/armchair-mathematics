```python
from collections import Counter

def mul_bracket(p, s):
    if s == 0:
        return [0]
    out, window = [], 0
    for i in range(len(p) + s - 1):
        if i < len(p):
            window += p[i]
        if i >= s:
            window -= p[i-s]
        out.append(window)
    return out

def div_bracket(p, s):
    # (1-q^s)Q=(1-q)P; verify exact division by multiplying back.
    out = []
    for i in range(len(p) - s + 1):
        out.append(p[i] - (p[i-1] if i else 0) +
                   (out[i-s] if i >= s else 0))
    assert mul_bracket(out, s) == p
    return out

def term(deg, factors):
    p = [1]
    for s in factors:
        p = mul_bracket(p, s)
    return [0]*deg + p

def signed_sum(terms):
    out = [0]*max(len(p) for _, p in terms)
    for sign, p in terms:
        for i, v in enumerate(p):
            out[i] += sign*v
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out

counts = Counter()
for m in range(2, 33):
    r, A, B = m-1, 3*m-2, 3*m-4
    a, b = B-2*r+1, B-r+2
    # Multiply the four supplied terms by L=[4][B+1][B+2][B+3][B+7].
    L = Counter([4, B+1, B+2, B+3, B+7])
    T1 = term(r, [3, 2, a+1, b+1, r+1, B+1, B+7])
    T2 = term(r-1, [4, 3, B+5, B+5, a+1, b, r])
    T3 = term(r, [4, a, b, r+1, B+3, B+7])
    T4 = term(r-1, [4, a+2, b+1, r, B+3, B+7])
    raw = signed_sum([(1,T1), (1,T2), (-1,T3), (-1,T4)])

    # Independent positive rewriting of the two differences, still times L.
    rewrite = signed_sum([
        (1, term(r+1, [2, a+1, b+1, r+1, B+1, B+7])),
        (1, term(r+a, [r+1, 2*r, b+1, 4, B+7])),
        (1, term(r+b, [r+1, r, a, 4, B+7])),
        (1, term(r, [r, 2, a, b, 4, B+3, B+7])),
        (1, term(r-1+a+2, [r, r-1, 4, B+3, B+7])),
        (1, term(r-1+B+3, [r, 3, a+1, b, 2, 2, 4])),
    ])
    assert raw == rewrite, m

    mu = (A, B)
    H = Counter(width-j + 3*(1+sum(w >= j for w in mu[i+1:]))
                for i, width in enumerate(mu) for j in range(1, width+1))
    D = sum((s-1)*v for s, v in H.items())
    p = raw
    for s in (L-H).elements():
        p = div_bracket(p, s)
    if m == 2:
        print("m=2: residual factors", list((H-L).elements()),
              "times polynomial (ascending coefficients)", p)
    for s in sorted((H-L).elements()):
        p = mul_bracket(p, s)

    p += [0]*(D+1-len(p))
    assert len(p) == D+1 and p == p[::-1]
    lo = next(i for i,v in enumerate(p) if v)
    hi = D-lo
    counts["positive"] += sum(v > 0 for v in p)
    counts["zero"] += p.count(0)
    counts["negative"] += sum(v < 0 for v in p)
    counts["interval_support"] += all(p[i] > 0 for i in range(lo, hi+1))
    counts["unimodal"] += all(p[i] <= p[i+1] for i in range(D//2))
    if m in (2, 3, 8, 16, 32) or min(p) < 0:
        print("m,mu,lambda,D,support,first four:",
              m, mu, (A-1, B+1-r, r), D, (lo, hi), p[lo:lo+4])
    if min(p) < 0:
        print("negative certificate:", next((i,v) for i,v in enumerate(p) if v < 0))
        break
print(dict(counts))
```
