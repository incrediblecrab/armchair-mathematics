```python
import sympy as s

q, u, v, y, t = s.symbols("q u v y t")
# u=q^(-(h-1)), v=q^(-(m-1)). Compute the two prefix power sums.
s1 = (1-u)/(q-1)
s2 = (1-u**2)/(q**2-1)
prefix_ratio = s.factor((s1**2-s2)/(2*s1))
ratio = s.factor(prefix_ratio + (u-v)/(q-1))
assert s.cancel(ratio - (1+u-(q+1)*v)/(q**2-1)) == 0
print("projection e2/e1:", prefix_ratio, " full ratio:", ratio)
print("upper bound using q>=2, u<=1/8, v>=0:", (1+s.Rational(1,8))/(2**2-1))

def elem(xs, k):
    a = [1]+[0]*k
    for z in xs:
        for j in range(k, 0, -1):
            a[j] += z*a[j-1]
    return a

def P0(mu, c):
    d = len(mu)-1
    return s.expand(sum((-1)**(d-j)*a*s.rf(c,j)/s.factorial(j)
                        for j,a in enumerate(mu)))

e = elem([q,q**2,q**3], 3)
r = s.factor(e[2]/e[3])
print("truncation n=4 ratio:", r, "at q=3:", r.subs(q,3))
print("numerator of 1/2-r at q=3+t, denominator 2q^3:",
      s.expand(s.cancel(2*q**3*(s.Rational(1,2)-r)).subs(q,3+t)))

for n in (4,5):
    mu = elem([2**i for i in range(1,n)], 3)
    p = P0(mu,y/2)
    print("truncation q=2 n=",n,"mu:",mu,"ratio:",s.Rational(mu[2],mu[3]),
          "P(1):",p.subs(y,1),"P(1+t):",s.expand(p.subs(y,1+t)))

# Principal projection at q=2, h=4, m=5: truncate the prefix
# characteristic polynomial by one coefficient, then multiply by the tail.
a = elem([2,4,8], 2)
mu = [i+j for i,j in zip(a+[0],[0]+[16*z for z in a])]
assert s.Rational(mu[-2],mu[-1]) == ratio.subs(
    {q:2,u:s.Rational(1,8),v:s.Rational(1,16)})
print("projection (q,h,m)=(2,4,5):",mu,"P(1):",P0(mu,s.Rational(1,2)))
```
