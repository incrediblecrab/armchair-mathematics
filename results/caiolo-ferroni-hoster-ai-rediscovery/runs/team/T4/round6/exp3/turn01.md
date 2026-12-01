```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb, lcm
import sympy as S

q, x = S.symbols("q x")
def P(v):
    return S.Poly(v, q, domain=S.QQ)

one, zero, Q = P(1), P(0), P(q)
pw = [Q**i for i in range(12)]
br = [sum(pw[:i], zero) for i in range(12)]
half = S.Rational(1, 2)

# T=(a,m,e): radical dimension, quotient dimension, and
# e=quadratic character of (-1)^floor(m/2) times the quotient determinant.
@cache
def hyper(T):
    a, m, e = T
    out = {}
    def put(t, n):
        if not n.is_zero:
            out[t] = out.get(t, zero) + n
    if a:
        put((a-1, m, e), pw[m]*br[a])
    if m:
        h = m//2
        if m % 2:
            iso = br[m-1]
            for f in (1, -1):
                put((a, m-1, f), (pw[m-1] + f*pw[h])*half)
        else:
            iso = br[m-1] + e*pw[h-1]
            for f in (1, -1):
                put((a, m-1, f), (pw[m-1] - e*pw[h-1])*half)
        put((a+1, m-2, e), iso)
    assert sum(out.values(), zero) == br[a+m]
    return out

@cache
def inside(T):
    a, m, e = T
    level = {T: one}
    allproper = {}
    for c in range(1, a+m+1):
        more = defaultdict(lambda: zero)
        for U, n in level.items():
            for V, b in hyper(U).items():
                more[V] += n*b
        level = {V: n.exquo(br[c]) for V, n in more.items()}
        assert sum(level.values(), zero)*br[c] == (
            one if c == 1 else prev_total
        )*br[a+m-c+1]
        prev_total = sum(level.values(), zero)
        allproper.update(level)
    return allproper

def flat(T):
    a,m,e = T
    return m == 0 or m >= 3 or (m == 2 and e == 1)

@cache
def chow(T):
    r = T[0]+T[1]
    if not r:
        return (one,), (one,)
    F, correction = [zero]*(r+1), [zero]*(r+1)
    for U, n in inside(T).items():
        if not flat(U):
            continue
        c = r-U[0]-U[1]
        w = n*(-1)**c
        for i, v in enumerate(chow(U)[0]):
            b = w*v
            correction[i+c] += b
            for j in range(c+1):
                F[i+j] -= b
    H = [f+b for f,b in zip(F,correction)]
    assert H.pop().is_zero and H == H[::-1]
    return tuple(F), tuple(H)

def gammas(H):
    D = len(H)-1
    rem, g = list(H), []
    for i in range(D//2+1):
        b = rem[i]
        g.append(b)
        for j in range(D-2*i+1):
            rem[i+j] -= b*comb(D-2*i,j)
    assert all(v.is_zero for v in rem)
    return g

def variations(signs):
    s = [i for i in signs if i]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(vals):
    H = S.Poly.from_list(vals[::-1],x,domain=S.QQ)
    sf = H.sqf_part()
    chain = sf.sturm()
    signs = [S.sign(p.LC()) for p in chain]
    return (sf.degree(), variations([s*(-1)**p.degree() for s,p in zip(signs,chain)]),
            variations([S.sign(p.nth(0)) for p in chain]), variations(signs))

def endpoints(r):
    return [(0,r,1)] if r%2 else [(0,r,1),(0,r,-1)]

def sign_table(g):
    # Evaluate at t=-c*q, then translate q=3+z. Clear one positive denominator.
    B = [(p*pw[j]).shift(3) for j,p in enumerate(g)]
    D = max(p.degree() for p in B)
    den = lcm(*(int(v.q) for p in B for v in p.all_coeffs()))
    rows = [[int(den*p.nth(k)) for p in B] for k in range(D+1)]
    def test(c):
        n,b = c.numerator,c.denominator
        weights = [(-n)**j*b**(len(g)-1-j) for j in range(len(g))]
        vals = [sum(v*w for v,w in zip(row,weights)) for row in rows]
        if vals[0] > 0 and min(vals) >= 0:
            return 1
        if vals[0] < 0 and max(vals) <= 0:
            return -1
        return 0
    return test

for r in range(7,11):
    gs = []
    for T in endpoints(r):
        H = chow(T)[1]
        g = gammas(H)
        gs.append(g)
        print("rank/type",r,T[-1],"gamma q-degrees", [p.degree() for p in g],
              "leading coefficients",[p.LC() for p in g],flush=True)
        for field in (3,5):
            vals = [p.eval(field) for p in H]
            res = sturm(vals)
            print(" q",field,"gamma",[p.eval(field) for p in g],
                  "(sqf degree,V-,V0,V+)",res,flush=True)
            if res != (r-1,r-1,0,0):
                print(" inspect H ascending:",vals,flush=True)
    tests = [sign_table(g) for g in gs]
    d = (r-1)//2
    print(" all types positive shifted constant/leading gamma:",
          all(min(p.shift(3).all_coeffs())>0 for g in gs for p in (g[0],g[-1])),flush=True)
    memo = {}
    for limit in (2,3,4,5,6,8,12,16,24,32,48):
        cuts = []
        for c in sorted({Fraction(n,b) for n in range(1,limit+1) for b in range(1,limit+1)}):
            if c not in memo:
                memo[c] = tuple(f(c) for f in tests)
            if all(s == (-1)**(1+len(cuts)) for s in memo[c]):
                cuts.append(c)
                if len(cuts) == d-1:
                    break
        if len(cuts) == d-1:
            print(" CERTIFIED shared cuts t=-q*c, c =",*[str(c) for c in cuts],flush=True)
            break
    else:
        print(" no shared linear cuts certified on this grid",flush=True)
```
