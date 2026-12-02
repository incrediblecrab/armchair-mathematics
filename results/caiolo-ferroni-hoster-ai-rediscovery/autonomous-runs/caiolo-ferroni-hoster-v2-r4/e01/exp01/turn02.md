```python
from functools import cache
from itertools import permutations
from math import comb, gcd
from sympy import ZZ
from sympy.polys.rings import ring

# Keep n free within the same proposed matroid family: w = n - 2.
P, q, w = ring("q,w", ZZ)
n = w + 2

@cache
def gaussian(s, b):
    if b == 0 or b == s:
        return P.one
    return gaussian(s-1, b-1) + q**b * gaussian(s-1, b)

def dual_chow(a):
    h = {(a, 2): [P.one]}
    for i in range(a, -1, -1):
        for j in range(2, -1, -1):
            D = a+2-i-j
            if not D:
                continue
            row = [P.zero]*D + [(-1)**D * P.one]
            for I in range(i, a+1):
                for J in range(j, 3):
                    d = I+J-i-j
                    if not d:
                        continue
                    N = gaussian(a-i, I-i) * (n if (j,J) == (0,1) else 1)
                    for e, v in enumerate(h[I,J]):
                        term = (-1)**(d+1) * N * v
                        for b in range(d+1):
                            row[e+b] = row[e+b] + term
            assert not row[-1] and row[:-1] == row[-2::-1]
            h[i,j] = row[:-1]
    return h[0,0]

def subdiscriminants(m):
    # For R(z)=A*z^m+..., return A^(2t-2) times each leading
    # t-by-t Newton-sum Hermite determinant of R.
    F, *g = ring("A,B,C,D,E", ZZ)
    A = g[0]
    c = [F.one] + [g[i]*A**(i-1) for i in range(1,m+1)]
    s = [m*F.one]
    for k in range(1,2*m-1):
        sk = -sum((c[j]*s[k-j] for j in range(1,min(k,m+1))), F.zero)
        s.append(sk - (k*c[k] if k <= m else 0))
    ds = []
    for t in range(1,m+1):
        v = F.zero
        for perm in permutations(range(t)):
            term = (-1)**sum(i > j for k,i in enumerate(perm) for j in perm[k+1:]) * F.one
            for i,j in enumerate(perm):
                term *= s[i+j]
            v += term
        ds.append(v.exquo(A**((t-1)*(t-2))))
    return ds

def substitute(f, g):
    val = P.zero
    for exps, v in f.items():
        term = v*P.one
        for i,e in enumerate(exps):
            if e:
                term *= g[i]**e
        val += term
    return val

def shift_q(f, b):
    if not b:
        return f
    out = {}
    for (i,j), v in f.items():
        for k in range(i+1):
            key = (k,j)
            out[key] = out.get(key,0) + v*comb(i,k)*b**(i-k)
    return P.from_dict(out)

def signature(f):
    vq = min(i for i,j in f)
    content = gcd(*(int(v) for v in f.values()))
    p = f.exquo(content*q**vq)
    for shift in (0,2):
        t = shift_q(p, shift)
        if min(t.values()) > 0 and (
            (shift == 0 and any(j == 0 for i,j in t)) or t.get((0,0),0) > 0
        ):
            return (vq, content, max(i for i,j in p), max(j for i,j in p),
                    shift, len(t), min(t.values()), t.get((0,0),0))
    return ("mixed even after shifting q by 2",)

def evaluate(f, Q, N):
    return sum(v*Q**i*(N-2)**j for (i,j),v in f.items())

for a in (7,5):
    m = (a+1)//2
    h = dual_chow(a)
    g = []
    for j in range(m+1):
        g.append(h[j] - sum((g[s]*comb(2*m-2*s,j-s) for s in range(j)),P.zero))
    assert g[0] == q**comb(a,2)*(n-1)
    ds = [substitute(d,g) for d in subdiscriminants(m)]
    expected = {7: 299085923849810806510404042190398762538273455407628288,
                5: 277903867602093490176}
    assert evaluate(ds[-1],2,5) == expected[a]
    print("a =", a, "; signatures (q valuation, positive content, residual degrees q,w,"
          " q shift, support size, minimum nonzero coefficient, constant after shift)")
    for name,polys in (("R coefficient",g),("cleared leading Hermite minor",ds)):
        for i,f in enumerate(polys):
            print(name, i + (name != "R coefficient"), signature(f), flush=True)
    if any(signature(f)[0] == "mixed even after shifting q by 2" for f in ds):
        for Q in (2,3,4,5,7,8,11,16,32,64,256):
            for N in sorted({2,3,4,5,Q,Q+1,Q**2,Q**2+1,Q**3,Q**4}):
                for t,f in enumerate(ds,1):
                    d = evaluate(f,Q,N)
                    if d < 0:
                        from fractions import Fraction
                        print("NEGATIVE MINOR", (a,Q,N), tuple(range(t)),
                              Fraction(int(d),int(evaluate(g[0],Q,N))**(2*t-2)),
                              "H* ascending", [evaluate(c,Q,N) for c in h], flush=True)
                        raise SystemExit
```
