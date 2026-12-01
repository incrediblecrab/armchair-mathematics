```python
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, count
from collections import Counter
import sympy as sp

m, z = sp.symbols("m z")

def prefixes(R, budget=4):
    if not R:
        yield ()
        return
    for a in range(1, budget + 2):
        for tail in prefixes(R-1, budget-a+1):
            yield (a,) + tail

def run_numerators(d):
    # G_d(z;m) = m * sum_i P_i(m) z^i / prod_u (m+s_u),
    # where s_u is the prefix-block mass strictly after cut u.
    R = len(d)
    s = list(accumulate(d[::-1]))[::-1]
    h = R//2
    A = [[F(0) for _ in d] for _ in range(h+1)]

    @cache
    def allowed(U):
        last_cut = 0
        prob = F(1)
        mass = d[0]
        for j in range(1,R):
            if U & (1 << (j-1)):
                last_cut = j
                mass = d[j]
            else:
                mass += d[j]
                prob *= F(d[j],mass)
        # Last decreasing run contributes the additional m/(m+s[last_cut]).
        return last_cut, prob

    for S in range(1 << (R-1)):
        if S & (S >> 1):
            continue
        i = S.bit_count()
        U = S
        while True:
            u, prob = allowed(U)
            A[i][u] += (-1)**(i-U.bit_count()) * prob
            if not U:
                break
            U = (U-1) & S

    factors = [sp.Poly(m+b,m,domain=sp.QQ) for b in s]
    D = sp.prod(factors)
    basis = [D.exquo(f) for f in factors]
    return [sum((v*p for v,p in zip(row,basis) if v),
                sp.Poly(0,m,domain=sp.QQ)) for row in A]

def primitive(p):
    return p.clear_denoms(convert=True)[1].primitive()[1]

for r, t in [(5,F(9,32)), (6,F(7,64))]:
    hist = Counter()
    exceptions = []
    for d in prefixes(r-1):
        ps = run_numerators(d)
        h = len(ps)-1
        p = primitive(-sum((-t.numerator)**i*t.denominator**(h-i)*c
                           for i,c in enumerate(ps)))
        assert p.eval(2)>0 and p.LC()>0
        boxes = p.intervals(inf=2,eps=sp.Rational(1,8))
        hist[(p.degree(),sum(mult for _,mult in boxes))] += 1
        if boxes:
            # At most one integer lies in each box. Also sample the
            # neighboring integers on both sides of each isolated root.
            test = {2}
            for (a,b),_ in boxes:
                test.update(range(max(2,int(sp.floor(a))-1),int(sp.ceiling(b))+2))
            assert all(p.eval(k)>0 for k in test)
            exceptions.append((d,boxes))
    print("r",r,"separator",t,"(degree, roots on [2,infinity)): counts",
          sorted(hist.items()),"profiles needing integer-only checks",len(exceptions),flush=True)

# Find a small explicit rank-seven obstruction directly from the run formula.
def at(ps,k):
    return primitive(sp.Poly.from_list([p.eval(k) for p in ps[::-1]],z,domain=sp.QQ))

t = sp.Rational(1,21)
def variations(g):
    seq = sp.Poly(g.as_expr().subs(z,-z),z).sturm()
    def V(y):
        vals = [p.LC() if y==sp.oo else p.eval(y) for p in seq]
        signs = [sp.sign(v) for v in vals if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return tuple(map(V,(0,t,sp.oo)))

dA = (1,1,1,2,3,2)
dB = (4,1,1,2,1,1)
ps = run_numerators(dA)
test = sum((-1)**i*21**(3-i)*p for i,p in enumerate(ps))
gB = at(run_numerators(dB),2)
vB = variations(gB)
assert vB[0]-vB[1]==2 and vB[0]-vB[2]==3
for k in count(2):
    if test.eval(k)>0:
        gA = at(ps,k)
        vA = variations(gA)
        if vA[0]==vA[1] and vA[0]-vA[2]==3:
            break
    assert k<1000000
for d,k0,g,v in [(dA,k,gA,vA),(dB,2,gB,vB)]:
    print("r 7 profile",d+(k0,),"primitive gamma ascending",g.all_coeffs()[::-1],
          "Sturm variations of G(-t) at 0,1/21,+infinity",v,flush=True)
```
