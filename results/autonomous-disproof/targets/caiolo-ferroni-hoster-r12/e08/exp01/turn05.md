```python
from math import comb
from fractions import Fraction
import sympy as sp

# Three capacities, with all three pairwise intersection bounds attained.
n, r = 13, 9
caps = [
    ({1, 2, 3, 4}, 3),
    ({5, 6, 7, 8, 9, 10, 11}, 6),
    ({1, 2, 5, 6, 7, 8, 9, 12, 13}, 8),
]
assert all(len(S & T) == k+l-r for i,(S,k) in enumerate(caps) for T,l in caps[:i])
E = (1 << n)-1
x = sp.Symbol("x")

def bits(m):
    while m:
        b = m & -m
        yield b
        m -= b

def literal(chosen):
    inequalities = [(sum(1 << (i-1) for i in S), k) for S,k in chosen]
    rk = [0]*(E+1)
    for m in range(1,E+1):
        if m.bit_count() <= r and all((m&S).bit_count() <= k for S,k in inequalities):
            rk[m] = m.bit_count()
        else:
            rk[m] = max(rk[m^b] for b in bits(m))
    assert rk[E] == r
    flat = [all(rk[m|b] > rk[m] for b in bits(E^m)) for m in range(E+1)]
    points = list(range(2,r+2))
    powers = [[a**j for j in range(r+1)] for a in points]
    H = [[1]+[0]*E for _ in points]

    for G in range(1,E+1):
        if not flat[G]:
            continue
        sub = [0]
        for b in bits(G):
            sub += [F|b for F in sub]
        size = len(sub)
        ranks = [rk[F] for F in sub]
        terms = [(i,F,rk[F],(-1)**(rk[G]-rk[F])) for i,F in enumerate(sub[:-1]) if flat[F]]
        for a,pw,h in zip(points,powers,H):
            v = [pw[j] for j in ranks]
            step = 1
            while step < size:
                for first in range(0,size,2*step):
                    for i in range(first,first+step):
                        v[i] -= v[i+step]
                step *= 2
            # Grouping subsets Y by closure gives mu(F,W) as the sum of
            # (-1)^|Y-F| for cl(Y)=W, F <= Y <= G. Hence v[i]/a^rk(F)
            # is chi^rev_{F,G}(a), before applying the rank-gap sign.
            total = 0
            for i,F,j,sgn in terms:
                red,rem = divmod(sgn*v[i],pw[j]*(a-1))
                assert rem == 0
                total += h[F]*red
            h[G] = total

    # r integer evaluations determine the polynomial of degree at most r-1.
    p = sp.Poly(sp.interpolate([(a,h[E]) for a,h in zip(points,H)],x),x,domain=sp.ZZ)
    h = [int(p.nth(i)) for i in range(r)]
    assert h == h[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return sum(flat),p,tuple(g)

records = []
for chosen in [[],*[ [cap] for cap in caps ],caps]:
    nf,p,g = literal(chosen)
    records.append((p,g))
    print("capacities", [k for S,k in chosen], "flats",nf,"gamma",g,flush=True)

p,g = records[-1]
assert p == sum((q-records[0][0] for q,_ in records[1:-1]),records[0][0])
q = p.sqf_part()
chain = q.sturm()

def variations(values):
    s = [sp.sign(v) for v in values if v != 0]
    return sum(a != b for a,b in zip(s,s[1:]))

print("mixed H*, ascending", list(reversed(p.all_coeffs())))
print("gcd(H*,H*')",p.gcd(p.diff()).as_expr(),"Sturm degrees",[s.degree() for s in chain])
print("square-free Sturm variations at -infinity,0,+infinity",
      variations([(-1)**s.degree()*s.LC() for s in chain]),
      variations([s.nth(0) for s in chain]),variations([s.LC() for s in chain]))
m = r-1
weights = [Fraction(sum(comb(len(S),j)*comb(n-len(S),m-j)
                        for j in range(k,min(m,len(S))+1)),comb(n,m)) for S,k in caps]
print("disjoint (r-1)-subset weights", [str(w) for w in weights],
      "residual", 1-sum(weights))
```
