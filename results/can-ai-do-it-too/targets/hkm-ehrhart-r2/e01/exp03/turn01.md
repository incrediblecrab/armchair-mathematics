```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, isqrt

import sympy as S

z = S.Symbol("z")
L = 47  # maximum degree: (20+14+14)-1

# D[j][p][q]: multiply the preceding table by 1+u/(1-u)+v/(1-v).
D = [[[int(p == q == 0) for q in range(L+1)] for p in range(L+1)]]
for j in range(1, L+2):
    old = D[-1]
    cols = [0]*(L+1)
    new = []
    for p in range(L+1):
        row, left = [], 0
        for q, v in enumerate(old[p]):
            row.append(v + left + cols[q])
            left += v
            cols[q] += v
        new.append(row)
    D.append(new)

@cache
def excluded(N, a):
    d = N-1
    delta = [0]*(d+2)
    A, B = D[a], D[N-a]
    for h in range(1, d+1):
        for p in range(1, h+1):
            for q in range(h-p+1, h+1):
                v = A[p][q]*B[h-p][h-q]
                # Excluded precisely for h <= s < p+q.
                delta[h] += v
                delta[min(p+q, d+1)] -= v
    return tuple(accumulate(delta))

@cache
def make(b, m):
    N = b+2*m
    d = N-1
    K = accumulate(D[N][h][h] for h in range(d+1))
    vals = tuple(v-excluded(N,b)[s]-2*excluded(N,m)[s] for s,v in enumerate(K))
    assert vals[:2] == (1, 1+2*(2*b*m+m*m))

    # Integer coefficients of 2^d d! H((X-1)/2) via Newton differences.
    coef, basis, dif = [0]*(d+1), [1], vals
    for k in range(d+1):
        c = dif[0]*(factorial(d)//factorial(k))*2**(d-k)
        for j, v in enumerate(basis):
            coef[j] += c*v
        basis = [v-(2*k+1)*w for v,w in zip([0]+basis, basis+[0])]
        dif = [v-u for u,v in zip(dif,dif[1:])]
    assert coef[d] > 0 and not any(coef[1-d%2::2])
    # F(y) is a positive constant times y^(d mod 2) Q(y^2).
    Q = S.Poly.from_list(
        [coef[j]*2**j*(-1)**((d-j)//2) for j in range(d,d%2-1,-2)],
        gens=z, domain=S.ZZ).primitive()[1]
    return Q, vals

def between(lo, hi):
    # A rational y strictly between the square roots of rational endpoints.
    assert 0 <= lo < hi
    n = 1
    while True:
        t = S.Rational(isqrt(int(lo*n*n))+1, n)
        if t*t < hi:
            return t
        n *= 2

def sturm_above(Q, x):
    # Positive rescaling of each signed remainder controls coefficient growth.
    result = 0
    for f, mult in Q.sqf_list()[1]:
        chain = [f, f.diff()]
        while chain[-1].degree() > 0:
            a, b = chain[-2:]
            r = -a.prem(b if b.LC() > 0 else -b)
            assert not r.is_zero
            chain.append(r.primitive()[1])
        def changes(values):
            signs = [S.sign(v) for v in values if v != 0]
            return sum(int(a != b) for a,b in zip(signs,signs[1:]))
        result += mult*(changes(p.eval(x) for p in chain)
                        - changes(p.LC() for p in chain))
    return result

def total_by_sturm(Q, d):
    zero_order = min(k[0] for k in Q.as_dict())
    return d%2 + 2*zero_order + 2*sturm_above(Q, 0)

def y_bounds(interval):
    a,b = interval
    n = 2**16
    return (S.Rational(isqrt(int(a*n*n)),n),
            S.Rational(isqrt(int(b*n*n))+1,n))

stats, witnesses, margins = Counter(), {}, []
for m in range(3,15):
    row = Counter()
    for b in range(m,m+7):
        d = b+2*m-1
        P, hp = make(b,m)
        C, hc = make(b-1,m)
        # Joint exact isolation distinguishes close roots and labels shared ones.
        iso = S.polys.polytools.intervals(
            [P.as_expr(),C.as_expr()], eps=S.Rational(1,2**16), strict=True)
        pos, totals = [], [d%2, (d-1)%2]
        simple_separate = True
        for (lo,hi), labels in iso:
            if hi < 0 or (hi == 0 and lo < 0):
                continue
            assert lo >= 0
            for i,k in labels.items():
                totals[i] += 2*k
            if hi == 0:
                simple_separate = False
            else:
                pos.append(((lo,hi),labels))
                simple_separate &= len(labels)==1 and sum(labels.values())==1
        pos.reverse()
        outer = [next((iv for iv,lab in pos if i in lab),None) for i in (0,1)]
        if all(iv is not None for iv in outer):
            (pl,pu),(cl,cu) = map(y_bounds,outer)
            margins.append((pl-cu,pu-cl,b,m))
        counts = [0,0]
        bad = None
        for j,((lo,hi),labels) in enumerate(pos):
            for i,k in labels.items():
                counts[i] += k
            if counts[0]-counts[1] not in (0,1):
                lower = pos[j+1][0][1] if j+1 < len(pos) else 0
                t = between(lower,lo)
                bad = (t,tuple(counts))
                break
        if totals != [d,d-1]:
            kind = "off-line"
        elif bad:
            kind = "outer reversal" if bad[1] == (0,1) else "interior failure"
        else:
            kind = "strict interlacing" if simple_separate else "weak interlacing"
        stats[kind] += 1
        row[kind] += 1
        if kind not in ("strict interlacing","weak interlacing"):
            if kind not in witnesses or d < witnesses[kind][0]:
                witnesses[kind] = (d,b,m,bad,totals)
    print("m =",m,dict(row),flush=True)

print("All 84 pairs:",dict(stats))
if margins:
    print("Smallest parent-minus-child outer-root gap lies in",
          (min(v[0] for v in margins),min(v[1] for v in margins)))
    print("Smallest lower bound (lower, upper, b, m):",min(margins))
for kind,(d,b,m,bad,totals) in witnesses.items():
    P,hp = make(b,m)
    C,hc = make(b-1,m)
    check = (total_by_sturm(P,d),total_by_sturm(C,d-1))
    assert list(check) == totals
    print(kind,"parent",(b,m,m),"child",(b-1,m,m),
          "degrees",(d,d-1),"Sturm real totals",check)
    if bad:
        t,counts = bad
        above = (sturm_above(P,t*t),sturm_above(C,t*t))
        assert above == counts
        print("rational cut y =",t,"Sturm counts strictly above =",above)
    print("Primitive Q coefficients, descending; variable z=y^2")
    print("parent",P.all_coeffs())
    print("child ",C.all_coeffs())
    print("H(0),...,H(d) for parent:",hp)
    print("H(0),...,H(d-1) for child:",hc)
```
