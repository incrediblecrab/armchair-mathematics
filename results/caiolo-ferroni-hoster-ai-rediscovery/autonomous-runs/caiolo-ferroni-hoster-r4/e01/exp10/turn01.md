```python
from math import comb
import sympy as sp

t = sp.Symbol("t")

def scan(q, max_rank):
    H = [[1]]
    B = [None, [1]]
    gaussian = [1]
    passed = []
    simple = True
    for r in range(1, max_rank + 1):
        gaussian = [1] + [
            gaussian[d - 1] + q**d * gaussian[d] for d in range(1, r)
        ] + [1]
        if r > 1:
            b = B[-1]
            a = q**(r - 1)
            B.append([a*v - w for v, w in zip([0] + b, b + [0])])
        h = [0]*r
        for d in range(1, r + 1):
            for i, b in enumerate(B[d]):
                c = gaussian[d]*b
                for j, v in enumerate(H[r - d]):
                    h[i + j] += c*v
        H.append(h)
        assert h == h[::-1] and h[0] == q**comb(r, 2)
        if r < 5:
            continue

        rem = h.copy()
        gamma = []
        for k in range((r - 1)//2 + 1):
            c = rem[k]
            gamma.append(c)
            for i in range(r - 2*k):
                rem[k + i] -= c * comb(r - 1 - 2*k, i)
        assert not any(rem)
        P = sp.Poly.from_list(gamma[::-1], t, domain=sp.ZZ).primitive()[1]
        intervals = P.intervals(sup=0)
        assert P.TC() != 0
        negative = sum(m for _, m in intervals)
        simple &= len(intervals) == P.degree()
        if q == 2 and r in (5, 6, 7):
            print("q=2 rank", r, "G ascending:", gamma,
                  "negative isolating intervals:", intervals, flush=True)
        if negative != P.degree():
            S = P.sqf_part()
            sturm = S.to_field().sturm()
            def variations(signs):
                s = [a for a in signs if a]
                return sum(a != b for a, b in zip(s, s[1:]))
            vm = variations([sp.sign(f.LC())*(-1)**f.degree() for f in sturm])
            vz = variations([sp.sign(f.TC()) for f in sturm])
            vp = variations([sp.sign(f.LC()) for f in sturm])
            print("DEFICIT q,r =", q, r, "G ascending =", gamma,
                  "sqf degree =", S.degree(), "Sturm V(-inf),V(0),V(+inf) =",
                  (vm, vz, vp), flush=True)
            return False
        passed.append(r)
    print("q =", q, "all ranks", passed[0], "through", passed[-1],
          "passed; all gamma zeros simple:", simple,
          "largest negative-root count:", len(intervals), flush=True)
    return True

for q, limit in [(2, 50), (3, 36), (4, 30), (5, 30), (7, 24), (8, 24), (9, 24)]:
    if not scan(q, limit):
        break
```
