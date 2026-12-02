```python
from math import comb
from sympy import Poly, QQ, ZZ, Rational, symbols, sign
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
z = symbols("z")

def gaussian(n, t):
    rows = [[R.one]]
    for a in range(1, n + 1):
        p = rows[-1]
        rows.append([R.one] + [p[i-1] + t**i * p[i] for i in range(1, a)] + [R.one])
    return rows

A, B = gaussian(7, u), gaussian(2, v)
h = {}
for a in range(8):
    for b in range(3):
        p = [R.zero for _ in range(max(1, a+b))]
        p[0] = R.one
        for i in range(a+1):
            for j in range(b+1):
                d = a+b-i-j
                if d < 2:
                    continue
                w = A[a][i] * B[b][j]
                for k, c in enumerate(h[i,j]):
                    for ell in range(1, d):
                        p[k+ell] += w*c
        h[a,b] = p

p = h[7,2][:]
g = []
for k in range(5):
    g.append(p[k])
    for j in range(9-2*k):
        p[k+j] -= g[k]*comb(8-2*k, j)
assert not any(p)
assert all(j <= 1 for f in g for i,j in f)
print("G at u=v=0, ascending:", [int(f.get((0,0),0)) for f in g])
print("For each gamma coefficient: min coefficient, lowest u power in [v^0], [v^1]")
for f in g:
    print(min(f.values()), [min((i for i,j in f if j == b), default=None) for b in (0,1)])

def spec(f, q, m):
    return sum(int(c)*Rational(1,q)**i*Rational(1,m)**j for (i,j),c in f.items())

def sturm(q,m):
    coeff = [spec(f,q,m) for f in g]
    G = Poly.from_list(coeff[::-1], z, domain=QQ)
    F = G.sqf_part()
    S = F.sturm()
    left = [int(sign(s.LC()))*(-1)**s.degree() for s in S]
    right = [int(sign(s.eval(0))) for s in S]
    def var(seq):
        seq = [s for s in seq if s]
        return sum(a != b for a,b in zip(seq,seq[1:]))
    return coeff, F.degree(), left, right, var(left)-var(right)

print("q=m=2: (G ascending, sqf degree, signs at -inf, signs at 0, root count)", sturm(2,2))

e,d,c,b,a = g
I = 12*a*c*0 + 12*a*e - 3*b*d + c*c
J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
D = 4*I**3 - J**2  # 27 times the quartic discriminant
assert D
U = max(i for i,j in D)
V = max(j for i,j in D)

def shift_certificate(q0,m0):
    # Coefficients of q^U m^V D(1/q,1/m), at q=q0+s, m=m0+t.
    T = [[0]*(V+1) for _ in range(U+1)]
    for (i,j), n in D.items():
        T[U-i][V-j] = int(n)
    T = [[sum(comb(i,k)*q0**(i-k)*T[i][j] for i in range(k,U+1))
          for j in range(V+1)] for k in range(U+1)]
    return [[sum(comb(j,l)*m0**(j-l)*row[j] for j in range(l,V+1))
             for l in range(V+1)] for row in T]

T = shift_certificate(2,2)
print("27*disc: (u,v) degrees, terms, negative coefficients:", (U,V), len(D), sum(c<0 for c in D.values()))
print("Shift by (2,2): nonzero/negative counts, constant, minimum nonzero coefficient:",
      sum(n!=0 for row in T for n in row), sum(n<0 for row in T for n in row),
      T[0][0], min(n for row in T for n in row if n))
if any(n<0 for row in T for n in row):
    qs = [2,3,4,5,7,8,9,11,13,16,25,32,64,127,256,1024,65536]
    ms = list(range(2,17)) + [32,64,256,1024,65536,10**9]
    tested = 0
    for q in qs:
        for m in sorted(set(ms+[q,q*q])):
            result = sturm(q,m)
            tested += 1
            if result[-1] < result[1]:
                print("COUNTEREXAMPLE:", q,m,result)
                break
        else:
            continue
        break
    else:
        print("No Sturm deficit in", tested, "finite specializations.")
```
