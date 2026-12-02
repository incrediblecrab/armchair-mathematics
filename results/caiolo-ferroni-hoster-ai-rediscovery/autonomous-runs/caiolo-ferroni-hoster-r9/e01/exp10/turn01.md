```python
from math import factorial
from sympy import QQ, Poly, Rational, symbols
from sympy.polys.rings import ring

# u=m-4, v=q-3. Work over QQ so the binomial factors are exact.
R, u, v = ring("u,v", QQ)
m, q = u + 4, v + 3
types = {r: [(r-j, j) for j in range(3) if r-j >= 1] for r in range(1, 6)}

def extensions(k, j, l, h):
    if l < k or h < j:
        return R.zero
    d = l-k
    choose = R.one * QQ(1, factorial(d))
    for i in range(d):
        choose *= m-k-i
    gaussian = q+1 if (j, h) == (0, 1) else R.one
    return choose * gaussian * q**((2-h)*d)

# f[mask] counts strict chains with exactly the indicated proper ranks.
f = []
for mask in range(32):
    paths = {(0, 0): R.one}
    for r in range(1, 6):
        if mask & (1 << (r-1)):
            paths = {(l,h): sum((n*extensions(k,j,l,h) for (k,j),n in paths.items()), R.zero)
                     for l,h in types[r]}
    f.append(sum(paths.values(), R.zero))

beta = f.copy()
for i in range(5):
    for mask in range(32):
        if mask & (1 << i):
            beta[mask] -= beta[mask ^ (1 << i)]

# Thm 4.9: stable omissions among ranks 1,2,3,4; complement in ranks 1,...,5.
G = [R.zero for _ in range(3)]
for omit in range(16):
    if not (omit & (omit << 1)):
        G[omit.bit_count()] += beta[31 ^ omit]
D = G[1]**2 - 4*G[0]*G[2]

def at(P, M, Q):
    return sum(c*(M-4)**i*(Q-3)**j for (i,j),c in P.items())

for name, P in zip(("G0","G1","G2","D"), [*G,D]):
    neg = [(e,str(c)) for e,c in sorted(P.items()) if c < 0]
    print(name, "bidegree", tuple(max(e[i] for e in P) for i in (0,1)),
          "nonzero coefficients", len(P), "negative coefficients", len(neg),
          "first negatives", neg[:6], "constant", at(P,4,3))
for M,Q in [(4,3),(5,3),(4,4),(8,9)]:
    print("m,q =",M,Q,"G =",tuple(str(at(P,M,Q)) for P in G),"D =",at(D,M,Q))

t = symbols("m")
for Q in [3,4,5,7,8,9,16,31,64,257,1024]:
    Du = Poly.from_dict({(i,): sum(c*(Q-3)**j for (k,j),c in D.items() if k==i)
                         for i in range(11)}, t, domain=QQ)
    Dm = Du.shift(-4)
    roots = Dm.intervals(inf=4, eps=Rational(1,10000))
    print("q =",Q,"sign at m=4", int(Dm.eval(4)>0) if Dm.eval(4)!=0 else 0,
          "roots in m>=4 (isolator,multiplicity)",roots,
          "tail leading coefficient",Dm.LC())
```
