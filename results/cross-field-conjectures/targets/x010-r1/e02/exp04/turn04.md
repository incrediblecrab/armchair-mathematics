```python
import sympy as S
R = S.Rational
r = R(47,15)
a,b,c,d = R(437,430),R(117,215),R(11,10),R(13,60)
h = lambda u: a+b*u
l = lambda u: d*u-c
s = S.symbols("s", real=True)
z, tau = c/d, r*c/((r-1)*d)
smin, smax = -a/b, -R(37,39)
W = h(s)-l(s)
red = S.factor

# Avoid assuming the omitted left cutoffs: use the upper left vertex, or
# its v=0 crossing if that vertex is farther left, and only fixed lower sites.
# This covers any left extension preserving the recovered spectral sites.
X = [(s,h(s)),(0,-c),(z,0),(tau,l(tau))]
m = -s*c/W
p = [c/W, h(s)*(1-s/tau)/W,
     m*(tau-z-h(s)/d)/(z*(tau-z)),
     m*h(s)/(d*tau*(tau-z))]
J = {(0,i):red(p[i]*(d*u-r*v)/W) for i,(u,v) in enumerate(X[1:],1)}
J[1,2] = -s*J[0,1]/z
J[2,3] = p[3]*tau/(tau-z)

assert red(sum(p)-1)==0
for i in range(4):
    for g,rate in enumerate((1,r)):
        assert red(sum(J.get(tuple(sorted((i,j))),0)*(X[i][g]-X[j][g])
                       for j in range(4) if j!=i)-p[i]*rate*X[i][g])==0
A,B = [red(sum(q*x[g]**2 for q,x in zip(p,X))) for g in range(2)]
assert red(A+s*z)==0 and red(B+b*d*A-a*c)==0 and a*c==1+b*d
# Exact positivity: these are the only nontrivial affine sign factors.
for f in (W, -s, 1-s/tau, tau-z-h(s)/d):
    assert min(f.subs(s,v) for v in (smin,smax))>0
assert h(smin)==0 and h(smax)==R(1,2)
assert [red(d*u-r*v) for u,v in X[1:]] == [r*c,c,0]
assert min(A.subs(s,v) for v in (smin,smax))>1
print("s interval",smin,smax,"min W",min(W.subs(s,v) for v in (smin,smax)),
      "min(tau-z-h/d)",red(tau-z-h(smax)/d))
print("A(s), B(s), min A:",A,B,A.subs(s,smax))
at = lambda f: red(S.sympify(f).subs(s,smax))
print("fixed left vertex example: masses",[at(q) for q in p])
print("nonzero cables:",{ij:at(j) for ij,j in J.items() if at(j)!=0})
print("moments:",at(A),at(B),"weight:",1/at(A))
```
