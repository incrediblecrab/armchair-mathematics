```python
from functools import cache
from math import comb, prod

def multiply(f, g):
    out = {}
    for i, c in f.items():
        for j, d in g.items():
            e = i + j
            out[e] = out.get(e, 0) + c*d
    return out

@cache
def scalar(n):
    return 1 if n == 0 else 2*prod(2 + 3*h + 5*(n-h) for h in range(1, n))

def test(p, q):
    S = 2*p + 2*q + 2
    B = S + 1

    @cache
    def P(n):
        if n == 0:
            return {0: 1}
        f = {1: 1}
        for h in range(1, n):
            f = multiply(f, {1: 1, B: h, 0: n-h})
        return f

    def K(i, j):
        f = P(i+j).copy()
        for e, c in multiply(P(i), P(j)).items():
            f[e] = f.get(e, 0) - c
        assert min(f.values()) >= 0
        return {e: c for e, c in f.items() if c}

    diag = multiply(K(p, q), K(p+1, q+1))
    off = multiply(K(p, q+1), K(p+1, q))
    interior = [0, 0, 0]  # negative, zero, positive
    full = [0, 0, 0]
    closest = first_negative = None
    value = 0
    for k in range(S+1):
        for u in range(S-k+1):
            v = S-k-u
            e = k+B*u
            d, o = diag.get(e, 0), off.get(e, 0)
            c = d-o
            sign = 1 + (c > 0) - (c < 0)
            full[sign] += 1
            value += c * 2**k * 3**u * 5**v
            if c < 0 and first_negative is None:
                first_negative = (p, q, k, u, v, d, o, c)
            if k >= 4 and min(u, v) >= 5:
                interior[sign] += 1
                if d and (closest is None or o*closest[1] > closest[0]*d):
                    closest = (o, d, p, q, k, u, v)

    (a,b,c), (d,e,f), (g,h,i) = [
        [scalar(row+col) for col in (0,q,q+1)] for row in (0,p,p+1)
    ]
    assert value == a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
    assert sum(interior) == comb(S-12, 2)
    assert sum(full) == comb(S+2, 2)
    sample = (diag.get(4+B*5, 0), off.get(4+B*5, 0))
    return interior, full, closest, first_negative, sample

tot = [0,0,0]
alltot = [0,0,0]
best = None
print("p q S | interior(-,0,+) | floor(10^6 * max interior off/diag)")
for p in (3,6,12,18):
    for gap in (1,4,12,24):
        q = p+gap
        counts, full, near, neg, sample = test(p, q)
        tot = [a+b for a,b in zip(tot, counts)]
        alltot = [a+b for a,b in zip(alltot, full)]
        print(p, q, 2*p+2*q+2, counts, 10**6*near[0]//near[1], flush=True)
        if best is None or near[0]*best[1] > best[0]*near[1]:
            best = near
        if neg:
            print("NEGATIVE (p,q,k,u,v,diag,off,det):", neg)
        if (p,q) == (3,4):
            print("sample (p,q,k,u,v)=(3,4,4,5,7): diag,off,det =",
                  *sample, sample[0]-sample[1])
print("Interior totals (-,0,+):", tot)
print("All homogeneous coefficient totals (-,0,+):", alltot)
print("Closest interior comparison (off,diag,p,q,k,u,v):", best)
```
