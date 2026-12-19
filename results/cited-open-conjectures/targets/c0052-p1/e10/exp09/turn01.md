```python
from math import comb, gcd
from functools import cache
from collections import Counter
import sympy as sp

z = sp.Symbol("z")
CAP = 22

def insert(P, p, r, final=False):
    # P[b,c] is the coefficient of x^(p+1-b-c) y^b z^c.
    parity = (p+r) % 2
    Q = {}
    @cache
    def column(v, k):
        return (comb(v+k, k), comb(v+k-1, k-1) if k else 0)
    @cache
    def side(u, v):
        k = (u+r-v)//2
        return column(v, k) if k >= 0 else (0, 0)
    totals = [CAP] if final else range(2*parity, min(CAP, p+r+1)+1, 2)
    for s in totals:
        x = p+r+1-s
        if x < 0:
            continue
        rows = [(b, c, w, *column(x, (s-b-c)//2))
                for (b,c), w in P.items() if b+c <= s]
        for d in range(parity, s//2+1, 2):
            f = s-d
            v = 0
            for b,c,w,A,a in rows:
                B,b1 = side(b,d)
                C,c1 = side(c,f)
                v += w*(A*(B*C-b1*c1)-a*(b1*C+B*c1+2*b1*c1))
            assert v >= 0
            if v:
                Q[d,f] = Q[f,d] = v
    return Q

def word(h,n):
    return (5, 2*h*n, 2*n*n+1, 2*(8-h)*n, 3)

prefix = insert({(0,0):1},0,5)
assert sum(prefix.values()) == 42

def slice_coeffs(h,n):
    P, p = prefix, 5
    for j,r in enumerate(word(h,n)[1:]):
        P = insert(P,p,r,final=(j==3))
        p += r
    assert p+1-CAP == 2*(n*n+8*n-6)
    return [P.get((2*j+1,21-2*j),0) for j in range(11)]

def gamma(S):
    assert S == S[::-1]
    g = []
    for j in range(6):
        g.append(S[j]-sum(v*comb(10-2*k,j-k) for k,v in enumerate(g)))
    return g

def decic(g):
    return [sum(v*comb(10-2*k,j-k) for k,v in enumerate(g)
                if 0 <= j-k <= 10-2*k) for j in range(11)]

def root_stats(g):
    # Actual degree, real roots with multiplicity, distinct strictly negative roots.
    f = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
    if f.degree()==5 and g[0]>0 and f.gcd(f.diff()).degree()==0:
        if f.count_roots(-sp.oo,0)==5:
            return (10,10,10)
    S = sp.Poly.from_list(decic(g)[::-1], z, domain=sp.ZZ)
    if S.is_zero:
        return ("zero",0,0)
    factors = S.sqf_list()[1]
    return (int(S.degree()),
            int(sum(m*f.count_roots(-sp.oo,sp.oo) for f,m in factors)),
            int(sum(f.count_roots(-sp.oo,0)-int(f.eval(0)==0) for f,m in factors)))

def recheck_failure(h,n):
    # No y,z symmetry shortcut; evaluate the original three-column determinant.
    p, P = 0, {(0,0):1}
    for r in word(h,n):
        Q = {}
        e = (p+r)%2
        for d in range(e,CAP+1,2):
            for f in range(e,min(CAP,p+r+1)-d+1,2):
                v = (p+r+1-d-f,d,f)
                count = 0
                for (b,c),w in P.items():
                    u = (p+1-b-c,b,c)
                    hh = [a+r-i for a,i in zip(u,v)]
                    if any(k<0 or k%2 for k in hh):
                        continue
                    L = []
                    for j,k2 in enumerate(hh):
                        k = k2//2
                        off = -comb(v[j]+k-1,k-1) if k else 0
                        col = [off]*3
                        col[j] = comb(v[j]+k,k)
                        L.append(col)
                    (a,b0,c0),(d0,e0,f0),(g0,h0,i0) = L
                    count += w*(a*(e0*i0-f0*h0)-b0*(d0*i0-f0*g0)+c0*(d0*h0-e0*g0))
                if count:
                    Q[d,f] = count
        p,P = p+r,Q
    return [P.get((2*j+1,21-2*j),0) for j in range(11)]

def check(h,n,g):
    s = root_stats(g)
    if s[0] != "zero" and s[1] < s[0]:
        S = recheck_failure(h,n)
        assert S == decic(g)
        print("COUNTEREXAMPLE",h,n,word(h,n),"i",n*n+8*n-6,
              "ascending S",S,"ascending Gamma",g,"root stats",s,flush=True)
        raise SystemExit
    return s

def differences(vals):
    v = list(vals)
    a = []
    while v:
        a.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    while len(a)>1 and a[-1]==0:
        a.pop()
    return a

def newton_eval(a,s):
    return sum(comb(s,k)*v for k,v in enumerate(a) if k<=s)

def power_basis(a):
    # Primitive integer multiple, with positive scaling, of p(12+s).
    w = list(a)
    mul = 1
    for k in range(len(w)-2,-1,-1):
        mul *= k+1
        w[k] *= mul
    v = [w[-1]]
    for k in range(len(w)-2,-1,-1):
        v = ([w[k]-k*v[0]] +
             [v[j-1]-k*v[j] for j in range(1,len(v))] + [v[-1]])
    content = gcd(*v)
    return [x//content for x in v] if content else v

def variations(v):
    signs = [x>0 for x in v if x]
    return sum(x!=y for x,y in zip(signs,signs[1:]))

def shifted_variations(v,a):
    if not a:
        return variations(v)
    w = v.copy()
    for i in range(len(w)-2,-1,-1):
        for j in range(i,len(w)-1):
            w[j] += a*w[j+1]
    return variations(w)

@cache
def discriminant_function(m):
    c = sp.symbols("c:"+str(m+1))
    D = sp.discriminant(sum(c[j]*z**j for j in range(m+1)),z)
    return sp.lambdify(c,D,modules="math",cse=True,docstring_limit=0)

for h in range(1,8):
    data = [None]+[gamma(slice_coeffs(h,n)) for n in range(1,124)]
    small = Counter(check(h,n,data[n]) for n in range(1,12))
    if h==1:
        print("example h=n=1: ascending S",decic(data[1]),"Gamma",data[1],
              "root stats",root_stats(data[1]),flush=True)
    coef = [differences(data[n][j] for n in range(12,123)) for j in range(6)]
    assert [newton_eval(a,111) for a in coef] == data[123]
    degrees = [len(a)-1 if any(a) else -1 for a in coef]
    m = max(j for j,d in enumerate(degrees) if d>=0)
    D = max(degrees)
    assert m >= 2
    # disc is homogeneous of degree 2m-2 in the coefficients. Interpolate
    # its scalar integer values rather than doing rational-function PRS.
    bound = (2*m-2)*D
    disc = discriminant_function(m)
    state = [a.copy() for a in coef[:m+1]]
    dv = []
    for s in range(bound+2):
        dv.append(disc(*(a[0] for a in state)))
        for a in state:
            for j in range(len(a)-1):
                a[j] += a[j+1]
    dn = differences(dv)
    assert len(dn)-1 <= bound and any(dn), ("generic multiple factor",h)
    # Nonzero discriminant proves square-freeness over Q(n). Its sole
    # square-free layer has exponent 1; there are no pairwise resultants.
    boundaries = [power_basis(a) for a in (coef[m],coef[0],dn)]
    v0 = [variations(b) for b in boundaries]
    active = [b for b,v in zip(boundaries,v0) if v]
    @cache
    def V(s):
        return sum(shifted_variations(b,s) for b in active)
    def at(s):
        return check(h,12+s,[newton_eval(a,s) for a in coef])
    # On (a,b] equal Budan-Fourier variations exclude any boundary root.
    # A unit interval containing possible boundaries has just one integer.
    parts = []
    def finite(a,b):
        if V(a)==V(b) or b==a+1:
            parts.append((12+a+1,12+b,at(a+1)))
        else:
            c = (a+b)//2
            finite(a,c)
            finite(c,b)
    if V(0)==0 and all(b[0]!=0 for b in boundaries):
        parts.append((12,"infinity",at(0)))
    else:
        parts.append((12,12,at(0)))
        a,b = 0,1
        while V(a):
            finite(a,b)
            a,b = b,2*b
        parts.append((12+a+1,"infinity",at(a+1)))
    print("h",h,"n=1..11",dict(small),"gamma n-degrees",degrees,
          "disc degree",len(dn)-1,"variations at 12 (LC,constant,disc)",v0,
          "integer intervals and (degree,real,distinct negative)",parts,flush=True)
print("All seven cuts decided.",flush=True)
```
