```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

a, b = sp.symbols("a b")

def block_counts(r, first, second):
    s = r - 2  # 4 for PG(3,q), 5 for U(5,n)
    def uniform(i, u, rank, size):
        return 1 if i == u else comb(size if i == rank else i, u)
    @cache
    def gaussian(j, v):
        if v == 0 or v == j:
            return 1
        return gaussian(j-1, v-1) + second**v * gaussian(j-1, v)
    @cache
    def count(i, j, u, v):
        if not (0 <= u <= i and 0 <= v <= j):
            return 0
        right = gaussian(j, v) if r == 6 else uniform(j, v, s, second)
        return uniform(i, u, 3, first) * right
    return count

def flag_gamma(r, first, second):
    s = r - 2
    count = block_counts(r, first, second)
    @cache
    def flags(i, j, mask):
        if not mask:
            return 1
        k = mask.bit_length()
        tail = mask ^ (1 << (k-1))
        return sum(count(i, j, u, k-u) * flags(u, k-u, tail)
                   for u in range(max(0, k-j), min(i, k)+1))
    full = (1 << (r-1)) - 1
    h = [flags(3, s, mask) for mask in range(full+1)]
    for bit in range(r-1):
        for mask in range(full+1):
            if mask & (1 << bit):
                h[mask] -= h[mask ^ (1 << bit)]
    gamma = [0] * ((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not S & (S << 1):
            gamma[S.bit_count()] += h[full ^ S]
    return tuple(gamma)

def direct_H(r, first, second):
    # Entry (l,h) sums over all lower flats of type l below one flat of type h.
    # In this representation incidence convolution is ordinary matrix multiplication.
    s = r - 2
    count = block_counts(r, first, second)
    states = sorted(((u,v) for u in range(4) for v in range(s+1) if u+v < r),
                    key=lambda z: (sum(z), z)) + [(3,s)]
    rank = [sum(z) for z in states[:-1]] + [r]
    L = len(states)
    Z = sp.Matrix([[count(i,j,u,v) for i,j in states] for u,v in states])
    mu = Z.inv()
    def evaluate(x):
        mu_rev = sp.Matrix(L, L, lambda i,j: mu[i,j]*x**(rank[j]-rank[i])
                            if i <= j else 0)
        chi_rev = mu_rev * Z
        H = [0]*L
        H[0] = 1
        for j in range(1,L):
            numerator = sum(H[i]*(-1)**(rank[j]-rank[i])*chi_rev[i,j]
                            for i in range(j))
            H[j], rem = divmod(numerator, x-1)
            assert rem == 0
        return H[-1]
    return evaluate

def interpolate_gamma(r):
    start = 2 if r == 6 else 6
    A = [0,1,2]
    B = [0,1,2,3,5,6,7] if r == 6 else [0,1,2,3,4]
    data = {(i,j): flag_gamma(r,4+i,start+j) for i in A for j in B}
    def inv_vandermonde(nodes):
        return sp.Matrix([[v**k for k in range(len(nodes))] for v in nodes]).inv()
    left, right = inv_vandermonde(A), inv_vandermonde(B).T
    G = []
    for k in range((r-1)//2+1):
        C = left * sp.Matrix([[data[i,j][k] for j in B] for i in A]) * right
        G.append(sp.Poly.from_dict({(i,j):C[i,j] for i in range(C.rows)
                                    for j in range(C.cols)}, (a,b), domain=sp.QQ))
    return start, G

def discriminant(G):
    if len(G) == 3:
        c,b1,a1 = G
        return b1**2 - 4*a1*c
    d,c,b1,a1 = G
    return b1**2*c**2 - 4*a1*c**3 - 4*b1**3*d - 27*a1**2*d**2 + 18*a1*b1*c*d

def signature(P):
    cs = P.coeffs()
    return (P.degree_list(), len(cs), min(cs), sum(c<0 for c in map(int, []))
            if not cs else sum(1 for c in cs if c < 0), P.coeff_monomial(1))

def alternating_witness(G):
    # Seek rational s>0 with a fixed sign for G(-s) over the whole shifted quadrant.
    coeffs = [g.as_dict() for g in G]
    support = sorted(set().union(*coeffs))
    deg = len(G)-1
    def sign_at(s):
        p,q = s.numerator,s.denominator
        weights = [(-p)**k * q**(deg-k) for k in range(deg+1)]
        vals = [sum(w*C.get(ij,0) for w,C in zip(weights,coeffs)) for ij in support]
        c0 = vals[support.index((0,0))]
        if c0 < 0 and max(vals) <= 0:
            return -1
        if c0 > 0 and min(vals) >= 0:
            return 1
        return 0
    nodes = sorted({Fraction(p,q) for p in range(1,21) for q in range(1,25)},
                   key=lambda z:(z.numerator+z.denominator,z.denominator))
    neg, pos = [], []
    for s in nodes:
        sign = sign_at(s)
        if sign == -1:
            neg.append(s)
            if deg == 2:
                return [s]
        elif sign == 1:
            pos.append(s)
        if deg == 3:
            pair = next(((u,v) for u in neg for v in pos if u<v), None)
            if pair:
                return pair
    return []

for r in (6,7):
    start,G = interpolate_gamma(r)
    print("rank",r,"shifted variables: first=4+a, second=",start,"+b")
    for first,second in [(4,start),(9,11),(31,17)]:
        g = tuple(p.eval({a:first-4,b:second-start}) for p in G)
        assert g == flag_gamma(r,first,second)
        direct = direct_H(r,first,second)
        # r distinct values identify H*, of degree at most r-1.
        for x in [-2,-1,0,*range(2,r-1)]:
            assert direct(x) == sum(v*x**k*(1+x)**(r-1-2*k) for k,v in enumerate(g))
        print("parameters",first,second,"gamma",g)
    D = discriminant(G)
    print("signature = (bidegree, nonzero count, least nonzero coefficient, negative count, constant)")
    print("gamma signatures:",[signature(p) for p in G])
    print("discriminant signature:",signature(D))
    ws = alternating_witness(G)
    for s in ws:
        P = sum((g*((-s.numerator)**k*s.denominator**(len(G)-1-k))
                 for k,g in enumerate(G)), G[0]*0)
        sg = 1 if P.coeff_monomial(1)>0 else -1
        print("s =",s,"sign G(-s) =",sg,"scaled sign-corrected signature",signature(sg*P))
    if any(c < 0 for c in D.coeffs()) and not ws:
        for j in list(range(65)) + [128,256,1024,65536]:
            if r==6 and len(sp.factorint(start+j))!=1:
                continue
            P = sp.Poly(D.as_expr().subs(b,j),a)
            if all(c>=0 for c in P.all_coeffs()):
                continue
            intervals = P.intervals(inf=0,eps=sp.Rational(1,10))
            print("second",start+j,"nonnegative discriminant-root isolators",intervals)
            for (lo,hi),mult in intervals:
                for i in {max(0,int(lo)-1),int(lo),int(hi)+1,int(hi)+2}:
                    if P.eval(i)<0:
                        print("CANDIDATE",r,4+i,start+j,flag_gamma(r,4+i,start+j),P.eval(i))
                        break
```
