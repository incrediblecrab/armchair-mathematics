```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction

seed = ((0,5), (0,2), (2,4), (0,4), (5,7), (7,9), (5,9))
zero = (0,) * 7
one = Counter({zero: 1})
unit = [tuple(int(i == j) for j in range(7)) for i in range(7)]

def mul(P, Q):
    out = Counter()
    for v, a in P.items():
        for w, b in Q.items():
            out[tuple(x+y for x, y in zip(v, w))] += a*b
    return out

@cache
def p(i, j):
    if i > j:
        return p(j, i)
    if j-i in (1, 9):
        return one
    if (i,j) in seed:
        return Counter({unit[seed.index((i,j))]: 1})
    for k, (u,v) in enumerate(seed):
        if i < u < j < v or u < i < v < j:
            num = mul(p(i,u), p(j,v)) + mul(p(i,v), p(j,u))
            return Counter({e[:k] + (e[k]-1,) + e[k+1:]: a
                            for e, a in num.items()})
    raise ValueError((i,j))

def rho(e):
    return e[:1] + e[4:] + e[1:4]

A, B = p(1,7), p(1,8)
assert Counter({rho(e): a for e,a in A.items()}) == p(2,6)
assert Counter({rho(e): a for e,a in B.items()}) == p(3,6)
assert (sum(A.values()), sum(B.values())) == (7,11)

def direct(F, d, q):
    target = (q,) + d + d
    return sum(a * F.get(rho(tuple(x-y for x,y in zip(target,e))), 0)
               for e,a in F.items())

@cache
def product(r, s):
    if r:
        return mul(product(r-1,s), A)
    if s:
        return mul(product(0,s-1), B)
    return one

print("r s | F terms | symmetric slices | selected slices,triples | "
      "strict,equal,failed targeted tests | full LC failures,gaps,nonunimodal | min targeted R")
overall = None
for degree in range(2,6):
    for r in range(1,degree):
        s = degree-r
        F = product(r,s)
        assert sum(F.values()) == 7**r * 11**s
        groups = defaultdict(list)
        diagonal = defaultdict(Counter)
        for (t,b0,b1,b2,c0,c1,c2), a in F.items():
            groups[b0-c0,b1-c1,b2-c2].append((t,b0,b1,b2,c0,c1,c2,a))
            diagonal[b0+c0,b1+c1,b2+c2][t] += a*a

        # A pair contributes to a symmetric slice iff its two b-c triples agree.
        # Swapping distinct exponents preserves both the slice and the power.
        slices = defaultdict(Counter)
        for group in groups.values():
            for i, (t,b0,b1,b2,c0,c1,c2,a) in enumerate(group):
                slices[b0+c0,b1+c1,b2+c2][2*t] += a*a
                for j in range(i):
                    u,_,_,_,h0,h1,h2,b = group[j]
                    slices[b0+h0,b1+h1,b2+h2][t+u] += 2*a*b

        selected = strict = equal = failed = badlc = gaps = badmode = 0
        best = firstbad = None
        for d, H in sorted(slices.items()):
            lo, hi = min(H), max(H)
            seq = [H[q] for q in range(lo,hi+1)]
            D = diagonal.get(d, {})
            assert all((H[q] - (D.get(q//2,0) if q%2 == 0 else 0)) % 2 == 0
                       for q in range(lo,hi+1))
            mode = seq.index(max(seq))
            gap = 0 in seq
            nonuni = (any(x>y for x,y in zip(seq[:mode],seq[1:mode+1])) or
                      any(x<y for x,y in zip(seq[mode:],seq[mode+1:])))
            gaps += gap
            badmode += nonuni
            for q in range(lo+1,hi):
                if H[q]**2 < H[q-1]*H[q+1]:
                    badlc += 1
                    if firstbad is None:
                        firstbad = (d,q,(H[q-1],H[q],H[q+1]))
            if firstbad is None and nonuni:
                firstbad = (d,lo,tuple(seq))
            T = sorted(t for t in D if t+1 in D)
            selected += bool(T)
            for t in T:
                q = 2*t+1
                a,b,c = (H[q+i] for i in (-1,0,1))
                ratio = Fraction(b*b,a*c)
                strict += ratio > 1
                equal += ratio == 1
                failed += ratio < 1
                rec = (ratio,r,s,d,q,(a,b,c),(D[t],D[t+1]))
                if best is None or rec < best:
                    best = rec

        ntests = strict+equal+failed
        print(r,s,"|",len(F),"|",len(slices),"|",(selected,ntests),"|",
              (strict,equal,failed),"|",(badlc,gaps,badmode),"|",
              str(best[0]) if best else "-", flush=True)
        if firstbad is not None:
            print("Failure (d, middle q or slice start, coefficients):",firstbad)
        if best is not None:
            ratio,_,_,d,q,triple,_ = best
            assert triple == tuple(direct(F,d,q+i) for i in (-1,0,1))
            if overall is None or best < overall:
                overall = best

print("Closest targeted test (R,r,s,d,middle q,full triple,"
      "equal-pair contributions at the two even neighbors):", overall)
```
