```python
from math import comb, factorial, gcd
from functools import cache, reduce
from sympy import ZZ, Poly, Rational, symbols
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
q = 2 + u
M = symbols("m")
zero, one = R.zero, R.one

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

def rank(T):
    s, i, j = T
    return s + i + 2*j

types = sorted(((s, i, j) for s in range(4) for i in range(7)
                for j in range(4) if s+i+2*j <= 6), key=rank)

def below(T, L):
    t, a, b = T
    s, i, j = L
    if s > t or j > b or i > a+b-j:
        return zero
    p = sum(C(b-j, k)*C(a, i-k)*(q+1)**k for k in range(min(i, b-j)+1))
    return gaussian(t, s)*q**((t-s)*(i+2*j))*C(b, j)*p

# Proposition 4.6: F_T = sum_{L<T} N(T,L) (-1)^(d+1) [d+1]_x F_L.
F = {(0, 0, 0): [one]}
for T in types[1:]:
    r = rank(T)
    f = [zero]*(r+1)
    for L, fl in F.items():
        d = r-rank(L)
        if d <= 0:
            continue
        w = (-1)**(d+1)*below(T, L)
        if w:
            for a, fa in enumerate(fl):
                z = w*fa
                for b in range(d+1):
                    f[a+b] += z
    assert f == f[::-1]
    F[T] = f

# Store [binom(m,k)] H in row k. Combining Propositions 4.6 and 4.7
# replaces [d+1]_x by [d]_x at the top, of rank 7.
H = [[zero]*7 for _ in range(7)]
for (s, i, j), fl in F.items():
    k = i+j
    d = 7-s-i-2*j
    w = ((-1)**(d+1)*gaussian(3, s)*q**((3-s)*(i+2*j))
         *C(k, i)*(q+1)**i)
    for a, fa in enumerate(fl):
        z = w*fa
        for b in range(d):
            H[k][a+b] += z

G = []
for h in H:
    g = []
    for a in range(4):
        g.append(h[a] - sum(C(6-2*j, a-j)*g[j] for j in range(a)))
    assert all(h[a] == sum(C(6-2*j, a-j)*g[j] for j in range(4))
               for a in range(7))
    G.append(g)

def at(p, U, V=0):
    return sum(int(c)*U**i*V**j for (i,j), c in p.items())

def numeric_gamma(Q, m):
    return [sum(C(m,k)*at(G[k][j], Q-2) for k in range(7)) for j in range(4)]

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def cubic_shift(start):
    # 720 times Gamma, exactly over ZZ[u,v], where m=start+v.
    g = [zero]*4
    fall = one
    for k in range(7):
        w = (720//factorial(k))*fall
        for j in range(4):
            g[j] += w*G[k][j]
        fall *= start+v-k
    return g

def stats(p):
    terms = list(p.items())
    return dict(degree=(max(i for (i,j),c in terms), max(j for (i,j),c in terms)),
                positive=sum(c>0 for _,c in terms), negative=sum(c<0 for _,c in terms),
                content=reduce(gcd, (int(c) for _,c in terms)),
                constant=int(p.get((0,0), 0)))

print("Coefficient order is constant through cubic; u=q-2.")
print("q=2 rows [binom(m,k)] Gamma, k=0..6:",
      [[at(p,0) for p in g] for g in G])
for m in (3,4,5,6):
    g = numeric_gamma(2,m)
    print("q=2 m=", m, "points=", 7+24*m, "gamma=", g, "discriminant=", disc(g))

certified = False
for start in (3, 5, 6, 8, 12):
    gs = cubic_shift(start)
    D = disc(gs)
    assert at(D,0,0) == 720**4*disc(numeric_gamma(2,start))
    print("m=v+",start," stats of 720^4 Delta:",stats(D), flush=True)
    if any(c < 0 for c in D.values()) or at(D,0,0) <= 0:
        continue
    fixed_ok = True
    for m in range(3,start):
        g = [sum(C(m,k)*G[k][j] for k in range(7)) for j in range(4)]
        dm = disc(g)
        print("fixed m=",m,"Delta in u:",stats(dm))
        fixed_ok &= all(c >= 0 for c in dm.values()) and at(dm,0)>0
    if fixed_ok:
        print("PROVED positive discriminant for all integer m>=3 and all real q>=2.")
        certified = True
        break

# Isolate any discriminant sign changes on the admissible real half-line for
# individual field sizes. Integer witnesses are always evaluated exactly.
if not certified or start > 3:
    D3 = disc(cubic_shift(3))
    for Q in (2,3,4,5,7,8,9,11,16,25,32,64,125,256,1024,65536):
        coeff = [0]*25
        for (i,j),c in D3.items():
            coeff[j] += int(c)*(Q-2)**i
        p = Poly.from_list(coeff[::-1], gens=M, domain=ZZ)
        if all(c >= 0 for c in coeff) and coeff[0] > 0:
            print("q=",Q,": no roots in m>=3 (positive shifted coefficients)")
            continue
        iso = p.intervals(inf=0, eps=Rational(1,32))
        print("q=",Q,": disjoint isolators (m coordinates, multiplicity):",
              [((a+3,b+3),e) for (a,b),e in iso])
        tests = {3}
        for (a,b),e in iso:
            tests.update(range(max(3,int(a)+2),int(b)+6))
        for m in sorted(tests):
            val = p.eval(m-3)
            if val < 0:
                g = numeric_gamma(Q,m)
                assert val == 720**4*disc(g)
                print("COUNTEREXAMPLE q,m,gamma,Delta:",Q,m,g,disc(g))
                break
```
