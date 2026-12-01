```python
from functools import cache
from math import comb
from sympy import factorint, isprime

@cache
def G(q, n, d):
    if not 0 <= d <= n:
        return 0
    if d == 0:
        return 1
    return G(q, n-1, d-1) + q**d * G(q, n-1, d)

def chow(r, h, q, k):
    # A H = B, where A_FG = (-1)^d (1+x+...+x^d), B_FG = (-x)^d.
    # Solve the top column; I denotes an infinity flat, O an outside flat.
    H = {(r, "O"): [1]}
    for i in reversed(range(r)):
        for t in (["I"] if i == 0 else ["I", "O"] if i <= h else ["O"]):
            p = [0]*(r-i) + [(-1)**(r-i)]
            for (j, s), v in H.items():
                if j <= i:
                    continue
                d = j-i
                if s == "I":
                    n = 0 if t == "O" else 1 if j == h else comb(k-i, d)
                else:
                    n = G(q, r-i, d)
                    if t == "I":
                        n -= G(q, r-1-i, d)
                if n:
                    a = -(-1)**d * n
                    for b, z in enumerate(v):
                        for e in range(b, b+d+1):
                            p[e] += a*z
            assert p.pop() == 0
            H[i, t] = p
    p = H[0, "I"]
    assert p == p[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(p[i] - sum(z*comb(r-1-2*j, i-j) for j,z in enumerate(g)))
    return p, g

@cache
def disc(r, h, q, k):
    g = chow(r, h, q, k)[1]
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*d*c*b*a

def diffs(v):
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return out

def summarize(cs):
    neg = [(idx,v) for idx,v in cs.items() if v < 0]
    pos = [(idx,v) for idx,v in cs.items() if v > 0]
    print("Newton coefficients (+,0,-):", (len(pos),len(cs)-len(pos)-len(neg),len(neg)),
          "origin:", cs[0,0], "max nonzero total order:",
          max(sum(idx) for idx,v in cs.items() if v))
    if neg:
        idx,v = min(neg, key=lambda p:(sum(p[0]),p[0]))
        print("first negative coefficient:",idx,v)

# On every flag, an i->j count has total (q,k)-degree <= (j-i)(r-j).
# Thus each gamma coefficient has total degree <= binom(r,2); the cubic
# and quadratic discriminants have total degree <= 84 and 30 respectively.
# Test the whole integer cone via its exact binomial-basis expansion.
for r,h,q0,k0 in [(7,2,2,3),(6,5,5,5)]:
    D = (4 if r == 7 else 2)*comb(r,2)
    print("cone (r,h,q,k) =", r,h,f"{q0}+u+v",f"{k0}+u", flush=True)
    rows = []
    witness = None
    for u in range(D+1):
        row = []
        for v in range(D-u+1):
            q,k = q0+u+v,k0+u
            z = disc(r,h,q,k)
            row.append(z)
            if z < 0 and witness is None and (isprime(q) if h == 5 else len(factorint(q)) == 1):
                witness = (q,k,chow(r,h,q,k),z)
        rows.append(diffs(row))
    cs = {(a,b):z for b in range(D+1)
          for a,z in enumerate(diffs([rows[u][b] for u in range(D-b+1)]))}
    summarize(cs)
    print("negative realizable grid witness:",witness)
    print("origin H, gamma:",chow(r,h,q0,k0),flush=True)

# The remaining line case is k=2, q=2+v.
print("line k=2, q=2+v")
summarize({(0,b):z for b,z in enumerate(diffs([disc(7,2,2+v,2) for v in range(85)]))})
print("origin H, gamma:",chow(7,2,2,2))
```
