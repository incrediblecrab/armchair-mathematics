```python
from functools import cache
from math import comb, prod, factorial
from collections import Counter
import sympy as s

def exactdiv(a, b):
    v, r = divmod(a, b)
    assert r == 0
    return v

def add(out, coeffs, weight, width):
    for i, c in enumerate(coeffs):
        for j in range(width):
            out[i+j] += weight*c

def gamma(H):
    residual = list(H)
    d = len(H)-1
    g = []
    for k in range(d//2+1):
        a = residual[k]
        g.append(a)
        for j in range(d-2*k+1):
            residual[k+j] -= a*comb(d-2*k, j)
    assert not any(residual)
    return tuple(g)

def chow(g):
    return tuple(sum(g[k]*comb(6-2*k,i-k) for k in range(4) if k <= i <= 6-k)
                 for i in range(7))

def compute_core(q):
    e = (-1)**((q-1)//2)
    top = (0,7,1)
    def linecount(d):
        return (q**d-1)//(q-1)

    @cache
    def hypers(T):
        a,d,D = T  # radical dimension, nondegenerate dimension, determinant character
        out = Counter()
        if a:
            out[a-1,d,D] += linecount(a)*q**d
        if d:
            base = q**(d-1)
            eps = D*e**(d//2)
            correction = eps*q**((d-2)//2) if d%2==0 else 0
            iso = (base-1)//(q-1) + correction
            if iso:
                out[a+1,d-2,D*e] += iso
            for u in (-1,1):
                N = base-correction if d%2==0 else base+eps*u*q**(d//2)
                if N:
                    out[a,d-1,D*u] += exactdiv(N,2)
        assert sum(out.values()) == linecount(a+d)
        return out

    def spanned(T):
        a,d,D = T
        return d==0 or d>=3 or (d==2 and D*e==1)

    @cache
    def below(T):
        a,d,_ = T
        level = Counter({T:1})
        out = dict(level)
        for k in range(1,a+d+1):
            nextlevel = Counter()
            for V,v in level.items():
                for W,w in hypers(V).items():
                    nextlevel[W] += v*w
            level = {W:exactdiv(w,linecount(k)) for W,w in nextlevel.items()}
            out.update(level)
        return {W:w for W,w in out.items() if spanned(W)}

    @cache
    def F(T,j):
        rank = sum(T[:2])+j
        if not rank:
            return (1,)
        out = [0]*(rank+1)
        for U,c in below(T).items():
            for i in range(j+1):
                gap = rank-sum(U[:2])-i
                if gap:
                    add(out,F(U,i),(-1)**(gap+1)*c*comb(j,i),gap+1)
        assert out == out[::-1]
        return tuple(out)

    def HP(n):
        out = [0]*7
        for T,c in below(top).items():
            r = sum(T[:2])
            for j in range(min(n,6-r)+1):
                gap = 7-r-j
                add(out,F(T,j),(-1)**(gap+1)*c*comb(n,j),gap)
        return gamma(out)

    values = [HP(n) for n in range(7)]
    B = []
    while values:
        B.append(values[0])
        values = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(values,values[1:])]
    assert HP(9) == tuple(sum(comb(9,j)*B[j][i] for j in range(7)) for i in range(4))
    return B

@cache
def FB(j):
    if not j:
        return (1,)
    p = [0]*(j+1)
    for i in range(j):
        gap = j-i
        add(p,FB(i),(-1)**(gap+1)*comb(j,i),gap+1)
    return tuple(p)

C = []
for j in range(7):
    out = [0]*7
    add(out,FB(j),(-1)**(7-j),7-j)
    C.append(gamma(out))
assert tuple(sum(comb(7,j)*C[j][i] for j in range(7)) for i in range(4)) == (-1,-114,-720,-272)
print("Correction, ascending binomial basis h:",C,flush=True)
assert compute_core(3)[0] == (1305750537,7442859879,7328891934,678000960)

z = s.symbols("z")
def bp(a,b,j):
    return s.Poly(prod(a*z+b-i for i in range(j)),z,domain=s.QQ)/factorial(j)
def combpolys(a,b):
    return [s.Poly(bp(a,b,j),z,domain=s.QQ) for j in range(7)]

# z is the ray parameter minus its smallest admissible integer.
rays = [('h=n',1,7,1,7),('h=n-1',1,8,1,7),('h=n-7',1,14,1,7),
        ('(8m,7m)',8,8,7,7),('(2m,m)',2,14,1,7)]
for q in (25,49,125):
    B = compute_core(q)
    print("q, Newton rows for gamma(P):",q,B,flush=True)
    for label,an,bn,ah,bh in rays:
        N,J = combpolys(an,bn),combpolys(ah,bh)
        g = [sum(N[j]*B[j][i]+J[j]*C[j][i] for j in range(7)) for i in range(4)]
        d,c,b,a = g
        D = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
        pos = [all(v>0 for v in p.all_coeffs()) for p in g]
        sg = [s.sign(v) for v in D.all_coeffs() if v]
        v = sum(x!=y for x,y in zip(sg,sg[1:]))
        ints = [] if v==0 else D.clear_denoms(convert=True)[1].intervals(inf=0,eps=s.Rational(1,8))
        print(label,"deg(g),deg(D),D(0) sign,Descartes V,positive gamma coeffs, nonnegative D-root boxes:",
              [p.degree() for p in g],D.degree(),s.sign(D.eval(0)),v,pos,ints,flush=True)
        if label=='h=n' and q==25:
            print("q=25,n=h=7: H ascending",chow([p.eval(0) for p in g]),flush=True)
        if ints or D.eval(0)<=0:
            checks = {0}
            for (lo,hi),mult in ints:
                checks.update(range(max(0,int(lo)-1),int(hi)+3))
            for k in sorted(checks):
                gv = [p.eval(k) for p in g]
                if D.eval(k)<=0:
                    print("Exceptional integer q,n,h; G; H; Delta:",q,an*k+bn,ah*k+bh,gv,
                          chow(gv),D.eval(k),flush=True)
```
