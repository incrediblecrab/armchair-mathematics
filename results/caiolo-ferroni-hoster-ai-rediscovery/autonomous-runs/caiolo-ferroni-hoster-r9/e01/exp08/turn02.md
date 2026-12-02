```python
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb

# Props. 4.6–4.7: for a proper lower flat of corank d, its contribution
# is (-1)^(d+1) F_lower times [d+1]_x for F, or [d]_x for H*.
@cache
def bracket(j):
    # Gamma vector of 1+x+...+x^j.
    return tuple((-1)**i * comb(j-i, i) for i in range(j//2+1))

@cache
def F(s, f, e, n, m):
    if not e and m:
        return F(s, f, 0, n, 0)
    r = s + 2*f + 2*e
    return aggregate(s, f, e, n, m, r, False) if r else (1,)

def aggregate(s, f, e, n, m, r, dual):
    # s free singleton blocks, f ordinary full lines, e distinguished full line.
    ans = [0] * ((r-int(dual))//2+1)
    choices = ((0,0,1),(1,0,m),(0,1,1)) if e else ((0,0,1),)
    for v, b, distinguished_mult in choices:
        for h in range(min(f, (r-1-v-2*b)//2)+1):
            bound = r-1-v-2*b-2*h
            ch = distinguished_mult * comb(f,h)
            for t in range(min(f-h,bound)+1):
                ct = ch * comb(f-h,t) * n**t
                for u in range(min(s,bound-t)+1):
                    p = u+t+v
                    d = r-p-2*h-2*b
                    mult = (-1 if d%2==0 else 1) * ct * comb(s,u)
                    lower = F(p,h,b,n,m)
                    w = bracket(d-int(dual))
                    for i, a in enumerate(lower):
                        for j, c in enumerate(w):
                            ans[i+j] += mult*a*c
    return tuple(ans)

@cache
def linegamma(r,k,n,m=None):
    e = int(m is not None)
    assert 2*(k+e) >= r
    return aggregate(0,k,e,n,m or 0,r,True)

def delta(g):
    a,b,c = g
    return b*b-4*a*c

def distinguished_D(k,n):
    # Coefficients in ordinary powers of m-3, not just three samples.
    a,b,c = linegamma(6,k,n,3)
    A,B,C = (y-x for x,y in zip((a,b,c),linegamma(6,k,n,4)))
    return (b*b-4*a*c, 2*b*B-4*(a*C+c*A), B*B-4*A*C)

def newton(fn, base, degrees):
    grid = list(product(*(range(d+1) for d in degrees)))
    vals = {u:fn(*(a+b for a,b in zip(u,base))) for u in grid}
    for j in range(len(base)):
        nxt = {}
        for u in grid:
            if u[j]: continue
            keys = [u[:j]+(i,)+u[j+1:] for i in range(degrees[j]+1)]
            diffs = [vals[v] for v in keys]
            for key in keys:
                nxt[key] = diffs[0]
                diffs = [tuple(b-a for a,b in zip(x,y)) for x,y in zip(diffs,diffs[1:])]
        vals = nxt
    return vals

assert linegamma(6,2,2,2) == (1,52,136)
assert linegamma(6,3,2) == (1,52,136)
assert delta(linegamma(6,7,5,39)) == sum(
    c*36**i for i,c in enumerate(distinguished_D(7,5)))

def dcert(k,n,dk,dn):
    vals = newton(distinguished_D,(k,n),(dk,dn))
    cols = list(zip(*vals.values()))
    neg = [sum(x<0 for x in col) for col in cols]
    print("D: base, degrees", (k,n),(dk,dn), "base coefficients",
          vals[0,0], "negative counts",neg,"minima",tuple(map(min,cols)), flush=True)
    return not any(neg) and vals[0,0][0]>0

# k,n degree <=5 in gamma, hence <=10 in Delta. Nonnegative mixed
# differences certify nonnegativity at all integer offsets, without a cutoff.
if not dcert(2,2,10,10):
    for k in range(2,8):
        dcert(k,2,0,10)
    dcert(8,2,10,10)

def sign_at(g,t):
    # Sign at z=-t, using integer homogeneous Horner evaluation.
    u,v = -t.numerator,t.denominator
    a, vp = g[-1], 1
    for b in reversed(g[:-1]):
        vp *= v
        a = a*u+b*vp
    return (a>0)-(a<0)

def separators(polys,r):
    # Rows are gamma vectors of Newton coefficients. The base row must
    # have strict sign, the other rows may vanish at a separating point.
    base = polys[0]
    polys = [p for p in polys if any(p)]
    d = len(base)-1
    if not (base[0]>0 and base[-1]>0 and all(p[0]>=0 and p[-1]>=0 for p in polys)):
        return []
    out = []
    for e in range(-2*r-2,12):
        for h in range(4,8):
            t = Fraction(h,4)*Fraction(2)**e
            target = (-1)**(len(out)+1)
            if sign_at(base,t)==target and all(target*sign_at(p,t)>=0 for p in polys):
                out.append(t)
                if len(out)==d-1: return out
    return out

from sympy import Poly, Symbol
z = Symbol("z")
for r in range(7,19):
    k0 = (r+1)//2
    # A proper flag uses at most r-1 nonempty blocks. Each chosen
    # singleton point on a block is selected at most once in the flag.
    V = newton(lambda k,n:linegamma(r,k,n),(k0,2),(r-1,r-1))
    w = separators([V[0,0]]+[p for u,p in V.items() if u!=(0,0)],r)
    d = (r-1)//2
    print("equal lines rank",r,"universal strict separators at minus",
          [str(t) for t in w], "complete",len(w)==d-1,flush=True)
    if len(w)==d-1: continue
    tested = 0
    for k,n in product([k0,k0+1,k0+2,r,3*r,101,10**6],
                       [2,3,4,7,16,101,10**6]):
        g = linegamma(r,k,n)
        if len(separators([g],r)) != d-1:
            p = Poly.from_list(g[::-1],z)
            nr = sum(mult for _,mult in p.intervals(sup=0))
            if nr != d:
                print("COUNTEREXAMPLE equal lines",r,k,n,g,
                      "nonpositive real roots with multiplicity",nr,flush=True)
                raise SystemExit
        tested += 1
    print("exact individual tests passed",tested,flush=True)
```
