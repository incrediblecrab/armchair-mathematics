```python
import sympy as s
M,r=s.symbols("M r", real=True)
L=1-M*r
x0=L*(s.Rational(1,2)-M)/(1-M)
# p_x=0, q_y=0, endpoint heights M and r*M. For M<=1/2
# the central interval is [x0,1/2], and W doubles there.
R=L*(1+r)/2+s.Rational(1,2)-x0-(1-r)*(s.Rational(1,4)-x0**2)/(2*L)
N,D=map(s.factor,s.fraction(s.factor(1-R)))
print("deficit numerator and denominator:",N,D)
a,b=s.symbols('a b',positive=True)
def pos(expr,sub):
    num,den=s.fraction(s.factor(expr.subs(sub,simultaneous=True)))
    num,den=s.expand(num),s.expand(den)
    print("positive orthant certificate:",num,"OVER",den)
pos(1-R,{M:a/(2*(1+a)),r:b/(1+b)})
print("M=1/2:",s.factor((1-R).subs(M,s.Rational(1,2))))
# Alternate start y=1/2, p_x=.5-M, same end q_y=0: no left tail
# to subtract, relative right end of the bonus interval is M.
D2=s.Rational(1,2)+M*(1-r)
R2=D2*(1+r)/2+M-(1-r)*M**2/(2*D2)
print("alternate start deficit:",s.factor(1-R2))
print("alternate at 1/2:",s.factor((1-R2).subs(M,s.Rational(1,2))))
print("derivative sign split: R2 = L(1+r)/2 + M/2 + M/(4L)  ->",
      s.simplify(R2-D2*(1+r)/2-M/2-M/(4*D2)))
```
