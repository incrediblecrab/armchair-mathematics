```python
from functools import cache
from fractions import Fraction
from math import comb, gcd
from collections import Counter
from time import monotonic
import sympy as sp

start = monotonic()
zero = (0, 0, 0)
c = sp.Symbol("c", real=True)

# Numerator of U^l V^b, with S=1 and H retained.
@cache
def num(l, b):
    if l == b == 0:
        return {(0, 0): 1}
    if l:
        prev, terms = num(l-1, b), ((0,0,1), (2,0,1), (1,1,4))
    else:
        prev, terms = num(l, b-1), ((0,1,1), (2,1,1), (1,0,1))
    out = {}
    for (a, h), v in prev.items():
        for da, dh, w in terms:
            key = a+da, h+dh
            out[key] = out.get(key, 0) + v*w
    return out

@cache
def products(k, h, j):
    out = {}
    for (a, b), u in num(k-h, h).items():
        for (i, t), v in num(0, j).items():
            key = a+i, b+t
            x, y = out.get(key, (0, 0))
            out[key] = x+u*v, y+a*u*v
    return tuple((a,b,x,y) for (a,b),(x,y) in out.items())

@cache
def den(d, q):
    if q < 0 or q % 2:
        return 0
    return comb(q//2+d-1, d-1) if d else int(q == 0)

@cache
def kernel(k, h, j, q):
    # Coefficients of [a^q] f V^j and [a^q](a f')V^j, by H-degree.
    d = 2*(k+j)
    out = [[0, 0] for _ in range(k+j+1)]
    for a,b,x,y in products(k,h,j):
        z = den(d, q-a)
        out[b][0] += x*z
        out[b][1] += y*z + 4*k*x*den(d+1, q-a-2)
    return tuple((b,x,y) for b,(x,y) in enumerate(out) if x or y)

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [(d-a,e-b,f-c) for (a,b,c),(d,e,f) in zip(values, values[1:])]
    return out

def rational_in(D):
    if D == sp.S.EmptySet:
        return None
    if isinstance(D, sp.Union):
        for part in D.args:
            v = rational_in(part)
            if v is not None:
                return v
        return None
    if isinstance(D, sp.FiniteSet):
        for v in D:
            if v.is_Rational:
                return Fraction(int(v.p), int(v.q))
        return None
    assert isinstance(D, sp.Interval), D
    n = 1
    while True:
        m = int(sp.floor(n*D.start))+1
        if D.end is sp.oo or sp.Rational(m,n) < D.end:
            return Fraction(m,n)
        n *= 2

def accepts(T, u, v=1):
    a,b,d = T
    return u*v*b >= u*u*a + v*v*d

def separator(C):
    # Each surviving triple is an exact symbolic quadratic constraint.
    # An accepted rational witnesses the full intersection; on failure,
    # intersect blocking quadratics exactly, including irrational endpoints.
    for T in C:
        a,b,d = T
        if a >= 0 and b <= 0 and d >= 0 and T != zero:
            return None
        if a > 0 and b*b < 4*a*d:
            return None
    for v in (6, 4, 8, 3, 5, 7, 9, 10, 2, 1, *range(11,33)):
        if all(accepts(T,v) for T in C):
            return Fraction(v)
    D = sp.Interval.open(0, sp.oo)
    w = rational_in(D)
    while w is not None:
        bad = next((T for T in C if not accepts(T,w.numerator,w.denominator)), None)
        if bad is None:
            return w
        a,b,d = bad
        sol = sp.solve_poly_inequality(sp.Poly(-a*c*c+b*c-d,c), ">=")
        D = D.intersect(sp.Union(*sol))
        w = rational_in(D)
    return None

def experiment(s):
    K, Nmin = 5+s, 10+s
    units = ((1,0,0),(0,1,0),(0,0,1))
    common = set(range(1,49))
    chosen = Counter()

    @cache
    def pull(suf, p, k, h):
        if not suf:
            return units[(h-s)//2] if k == K and h in (s,s+2,s+4) else zero
        return apply(suf[0], suf[1:], p, k, h)

    def apply(r, tail, p, k, h):
        e = p+1-2*k
        assert e >= 0
        A = B = C = 0
        for j in range(0 if tail else K-k, min(r,K-k)+1):
            q = r-j
            if j and e+q < j:
                continue
            z = comb(e+q-1,j-1) if j else 1
            for b,x,y in kernel(k,h,j,q):
                if j:
                    v, rem = divmod(z*(e*x+y),j)
                    assert rem == 0
                else:
                    v = x
                if v:
                    a1,b1,c1 = pull(tail,p+r,k+j,b)
                    A += v*a1
                    B += v*b1
                    C += v*c1
        return A,B,C

    def constraints(tail, r0, infinite):
        C = set()
        m = sum(tail)
        parity = (s-m-r0) % 2
        for k in range(K+1):
            if k == 0:
                if parity or m+r0 < Nmin:
                    continue
                p0, dp = 0, 0  # empty prefix x, evaluated separately
            else:
                p0 = max(1,2*k-1,Nmin-m-r0)
                p0 += (parity-p0) % 2
                dp = K-k
            for h in range(parity,k+1,2):
                grid = []
                for ir in range(3*K+1 if infinite else 1):
                    r = r0+2*ir
                    grid.append(differences([
                        apply(r,tail,p0+2*ip,k,h) for ip in range(dp+1)
                    ]))
                for col in zip(*grid):
                    for T in differences(list(col)):
                        g = gcd(*T)
                        if g:
                            C.add(tuple(v//g for v in T))
        return C

    def record(C,w):
        chosen[str(w)] += 1
        common.difference_update([v for v in common if not all(accepts(T,v) for T in C)])

    def sturm(profile,T):
        t = sp.Symbol("t")
        P = sp.Poly(sum(u*t**j*(1+t)**(5-2*j) for j,u in enumerate(T)),t)
        if P.is_zero:
            print("zero row", profile)
            return
        S = P.sqf_part()
        chain = S.sturm()
        def var(side):
            signs = [sp.sign(U.LC())*side**U.degree() for U in chain]
            return sum(a != b for a,b in zip(signs,signs[1:]))
        v0,v1 = var(-1),var(1)
        print("DIRECT", profile, "i",sum(profile)//2-5,"gamma",T,
              "ascending P",P.all_coeffs()[::-1],"sqf degree",S.degree(),
              "Sturm",v0,v1,"nonreal",S.degree()-(v0-v1),flush=True)

    for profile in [(Nmin,), (1,Nmin-1), (2,Nmin-2), (1,)*Nmin]:
        T = pull(profile,0,0,0)
        print("sample",profile,"gamma",T,"L(6)",6*T[1]-36*T[0]-T[2],flush=True)

    unresolved = [()]
    for depth in range(1,13):
        nxt, tail_holes, closed = [], [], 0
        for tail in unresolved:
            if monotonic()-start > 267:
                print("TIME LIMIT before suffix",s,tail,"depth",depth,flush=True)
                return
            # r >= Nmin is a genuine polynomial on each step-two grid:
            # q=r-j>=0, the extraction denominator has power <=2(k+j)+1,
            # and the remaining suffix has p-degree <=K-k-j.
            R = Nmin
            for parity_class in range(2):
                r0 = R+parity_class
                C = constraints(tail,r0,True)
                w = separator(C)
                if w is None:
                    tail_holes.append((r0,tail))
                else:
                    record(C,w)
                    closed += 1
            for r in range(1,R):
                C = constraints(tail,r,False)
                w = separator(C)
                if w is not None:
                    record(C,w)
                    closed += 1
                    continue
                profile = (r,)+tail
                nxt.append(profile)
                n = sum(profile)
                if n >= Nmin and n%2 == s:
                    T = pull(profile,0,0,0)
                    w0 = separator({T})
                    if w0 is None:
                        sturm(profile,T)
                    else:
                        record({T},w0)
        print("parity",s,"depth",depth,"closed",closed,"open",len(nxt),
              "open suffixes",nxt[:40],"unbounded holes",tail_holes[:20],
              "common integers",sorted(common),"elapsed",round(monotonic()-start,1),flush=True)
        if tail_holes:
            print("INCOMPLETE: mixed grids need further subdivision",flush=True)
            return
        if not nxt:
            print("ALL SUFFIXES CLOSED",s,"witness frequencies",dict(chosen),flush=True)
            return
        unresolved = nxt

for parity in (0,1):
    experiment(parity)
```
