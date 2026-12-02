```python
from collections import Counter, defaultdict
from itertools import permutations
import sympy as sp

H = {((0,0,0), 0): 1}
for i,j in permutations(range(3), 2):
    for h in (0,1):
        U = Counter(H)
        for (d,e), n in H.items():
            f = list(d)
            f[i] += 1
            f[j] -= 1
            U[tuple(f),e+h] -= n
        H = {k:v for k,v in U.items() if v}
orbit = defaultdict(Counter)
for (d,h), c in H.items():
    orbit[tuple(sorted(d))][h] += c

# z is the upper-edge variable, Y=z^m. Clear the common denominator
# (z;z)_{m+5}^3 in the same three-pattern Gaussian sum, also stripping
# (z;z)_{3m-1}; the remaining sum is independent of m.
def times_binom(P, a, b, sign=-1):
    S = Counter(P)
    for (i,j), v in P.items():
        S[i+a,j+b] += sign*v
    return {k:v for k,v in S.items() if v}

out = Counter()
for d, hz in orbit.items():
    for p in (0,1,2):
        c = [1-p+d[0], 1-p+d[1], -1+p+d[2]]
        start = p*(p-1)+p*d[2]+sum(x*x for x in d)//2
        B = {(p,start+h):v for h,v in hz.items() if v}
        if p == 1:
            B = times_binom(B,0,1,+1)
        for i in range(1,3-p):
            B = times_binom(B,2,i-p-d[2])
        for r in c:
            for i in range(r+1,6):
                B = times_binom(B,1,i)
        out.update(B)
out = {k:v for k,v in out.items() if v}
assert all(v%6 == 0 for v in out.values())
Z,Y = sp.symbols("z Y")
lo = min(j for (i,j) in out)
S = sp.Poly.from_dict({(i,j-lo):v//6 for (i,j),v in out.items()}, (Y,Z))
print("Laurent z shift, degrees, terms:",lo,S.degree_list(),len(S.terms()))
u,factors = sp.factor_list(S)
print("unit:",u)
for f,e in factors:
    print("factor",e,f.degree_list(),len(f.terms()),f.as_expr())
```
