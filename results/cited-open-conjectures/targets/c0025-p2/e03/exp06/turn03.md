```python
from fractions import Fraction as F
import sympy as s

x = s.symbols("x")
A, B = x**2+x+1, x**2-x+1
P5, P9, P12 = x**4+x**3+x**2+x+1, x**6+x**3+1, x**4-x**2+1
weyl, target = F(371,810), F(89,325)
laws = {}
for g in (1,3):
    # g=gcd(3,q-1). Entries are (Weyl centralizer, torus order,
    # number of elements NOT retained) for the nine contributing classes.
    tail = 12*A-11 if g==1 else 36*A-81
    rows = [
        (108,(x-1)**2*A**2,(x-1)**2*(2*A-g)),
        (10,(x-1)*(x+1)*P5,(x-1)*(x+1)*(x**3+x+1)),
        (36,(x-1)*(x+1)*A**2,(x-1)*(x+1)*(2*A-g)),
        (12,(x-1)*(x+1)*A*B,(x-1)*(x+1)*g),
        (12,A*P12,g),
        (9,P9,g),
        (72,A*B**2,g*(2*x-1)**2),
        (36,(x+1)**2*A*B,(x+1)**2*g),
        (648,A**3,tail)
    ]
    assert sum(F(1,c) for c,T,m in rows)==weyl
    loss = ((2*A-g)/(27*A**2) + (x**3+x+1)/(10*P5) + g/(9*A*B)
            + g/(12*A*P12) + g/(9*P9) + g*(2*x-1)**2/(72*A*B**2)
            + tail/(648*A**3))
    assert s.cancel(loss-sum(m/(c*T) for c,T,m in rows))==0
    expr = s.cancel(s.Rational(weyl.numerator,weyl.denominator)-loss)
    n,d = s.fraction(expr)
    laws[g] = (s.Poly(n,x),s.Poly(d,x))
    assert d.subs(x,2)>0 and s.Poly(d,x).LC()>0
    assert all(t>=0 for t in s.Poly(d,x).shift(2).all_coeffs())
    assert s.limit(expr,x,s.oo)==s.Rational(371,810)

def value(q):
    n,d = laws[3 if q%3==1 else 1]
    return F(int(n.eval(q)),int(d.eval(q)))

assert value(2)==F(109708076,272449359)
assert value(3)==F(305800895255,719830504393)
assert value(4)==F(1157300607593684,2675985343876845)
assert value(179)==F(8124623242763005106642248016775869649549080697945290857,
                     17760026721769133359698639201994318267907264593314854535)
print("q=2, all derangements:",value(2))
regular = F(60,10*93)+F(36,36*147)+F(84,12*91)+F(72,9*73)
print("q=2, regular semisimple derangements:",regular,"below bound:",regular<target)
print("q=2, derangements with singular semisimple part:",value(2)-regular)

# Positive coefficients after translating the numerator of delta(x+1)-delta(x)
# to the first admissible integer in each residue. No numerical fitting.
for r in range(3):
    n,d = laws[3 if r==1 else 1]
    N,D = laws[3 if r==0 else 1]
    start = 2+(r-2)%3
    h = (N.shift(1)*d-n*D.shift(1)).shift(start)
    a = h.all_coeffs()
    print("q mod 3, start, degree, strictly positive coefficients:",r,start,h.degree(),
          sum(z>0 for z in map(int,a)),"of",len(a))
    assert all(z>0 for z in a)

# Shorter minimum certificate: q>=3 gives A>=13, B>=7, P12>=73,
# P9>=757, q*(q^3+q+1)<=P5 and 2*q-1<=B.
loss_bound = (F(2,27*13)+F(1,30)+F(3,9*13*7)+F(3,12*13*73)
              +F(3,9*757)+F(3,72*13)+F(36,648*13**2))
print("Uniform elementary lower bound for q>=3:",weyl-loss_bound,
      "; exceeds q=2 by",weyl-loss_bound-value(2))
assert weyl-loss_bound>value(2)>target
```
