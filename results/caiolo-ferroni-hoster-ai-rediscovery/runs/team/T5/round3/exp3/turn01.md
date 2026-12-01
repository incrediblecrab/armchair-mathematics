```python
from math import comb, factorial, prod, gcd
from functools import cache, reduce
from fractions import Fraction
from collections import Counter
import sympy as sp

N = 14
ms = [*range(2, 17), 32, 64, 256]
t = sp.Symbol("t")

@cache
def S(n, b):
    if b < 0 or b > n:
        return 0
    if n == 0:
        return int(b == 0)
    return b*S(n-1, b) + S(n-1, b-1)

B = [[(-1)**i * comb(j-i, i) for i in range(j//2+1)] for j in range(N+1)]

def endpoints(m):
    # Only the marked rank-one restriction is reached.
    full, step, ends = {1: [1]}, {1: [0]}, {}
    for n in range(2, N+1):
        ep = []
        for k in (0, n):
            a = [(-1)**(n+1)*v for v in B[n-1]]
            for b in range(1, n):
                j = n-b
                flats = S(n,b)*m**j + k*S(n-1,b)*m**(j-1)
                flats += sum(comb(n,z)*S(n-z,b)*m**(j-z) for z in range(2,j+1))
                # Sum of unmarked singleton-block counts over empty-Z flats.
                unmarked = (n-k)*S(n-1,b-1)*m**j
                upper = [flats*v-unmarked*w for v,w in zip(full[b],step[b])]
                for i,u in enumerate(B[j]):
                    for h,v in enumerate(upper):
                        a[i+h] += (-1)**(j+1)*u*v
            assert a[0] == ((n-1)*(m-1)+k)*prod(1+i*m for i in range(n-1))
            ep.append(a)
        ends[n] = ep
        full[n] = ep[1]
        assert all((v-u)%n == 0 for u,v in zip(*ep))
        step[n] = [(v-u)//n for u,v in zip(*ep)]
    return ends

data = {m: endpoints(m) for m in ms}

def sturm(a):
    p = sp.Poly.from_list(a[::-1], t, domain=sp.QQ)
    s = p.sqf_part()
    chain = [s, s.diff()]
    while chain[-1].degree() > 0:
        rem = -chain[-2].rem(chain[-1])
        assert not rem.is_zero
        chain.append(rem.primitive()[1])
    def variations(vals):
        signs = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(i != j for i,j in zip(signs,signs[1:]))
    return (s.degree(), variations([(-1)**f.degree()*f.LC() for f in chain]),
            variations([f.TC() for f in chain]))

def chow(a,n):
    return [sum(c*comb(n-1-2*i,j-i) for i,c in enumerate(a)
                if 0 <= j-i <= n-1-2*i) for j in range(n)]

for n in range(9,15):
    counts = Counter()
    for m in ms:
        left,right = data[m][n]
        for k in range(n+1):
            a = [u+k*((v-u)//n) for u,v in zip(left,right)]
            assert a[0] == ((n-1)*(m-1)+k)*prod(1+i*m for i in range(n-1))
            assert min(a) > 0
            s,vm,v0 = sturm(a)
            counts[s,vm,v0] += 1
            if vm-v0 < s:
                print("COUNTEREXAMPLE n,m,k", n,m,k, "G ascending",a,
                      "H* ascending",chow(a,n),"squarefree degree,V-,V0",s,vm,v0,flush=True)
                raise SystemExit
    print("rank",n,"(squarefree degree,V-,V0): multiplicity",dict(counts),flush=True)

# Degree in m is at most n-1: a drop of j with b=n-j surviving
# blocks contributes a multiplicity of degree at most j, times G_b.
# Reconstruct Q_h(t)=(n-1)! [y^h] G(2+y,t) at each marking endpoint.
def shifted(n,e):
    d = n-1
    dif = [data[2+i][n][e][:] for i in range(d+1)]
    out = [[0]*len(dif[0]) for _ in range(d+1)]
    fall = [1]
    for i in range(d+1):
        for h,c in enumerate(fall):
            for j,v in enumerate(dif[0]):
                out[h][j] += (factorial(d)//factorial(i))*c*v
        fall = [u-i*v for u,v in zip([0]+fall,fall+[0])]
        dif = [[v-u for u,v in zip(a,b)] for a,b in zip(dif,dif[1:])]
    for m in ms:
        for j,c in enumerate(data[m][n][e]):
            assert sum(q[j]*(m-2)**h for h,q in enumerate(out)) == factorial(d)*c
    return out

# Scan negative rationals outward from 0. Keep the simplest separator
# in each successive band of strict common signs.
grid = {Fraction(p,q) for p in range(1,53) for q in range(1,53)}
grid.update(Fraction(48+i,48)*Fraction(2)**h for h in range(-24,17) for i in range(48))
grid = sorted(grid)

def evneg(a,r):
    p,q = r.numerator,r.denominator
    v,den = a[-1],1
    for z in a[-2::-1]:
        den *= q
        v = -p*v+z*den
    return v

def separators(polys,g):
    if not all(a[0]>0 and a[g]>0 for a in polys):
        return None
    pts,idx = [],0
    for i in range(1,g):
        band = []
        while idx < len(grid):
            r = grid[idx]
            if all((-1)**i*evneg(a,r)>0 for a in polys):
                band.append(r)
            elif band:
                break
            idx += 1
        if not band:
            return None
        pts.append(-min(band,key=lambda r:(r.numerator+r.denominator,r.denominator)))
    return pts

for n in range(9,15):
    g = (n-1)//2
    polys = shifted(n,0)+shifted(n,1)
    pts = separators(polys,g)
    if pts is not None:
        print("ALL m>=2 certificate, rank",n,"from 0 toward -infty:",
              list(map(str,pts)),"shifted coefficient polynomials",len(polys),flush=True)
    else:
        pts = separators([a for m in ms for a in data[m][n]],g)
        print("rank",n,"no uniform shifted-coefficient certificate found;",
              "sample-grid separators",None if pts is None else list(map(str,pts)),flush=True)
print("n=9,m=2 endpoint gamma coefficients, ascending:",data[2][9])
```
