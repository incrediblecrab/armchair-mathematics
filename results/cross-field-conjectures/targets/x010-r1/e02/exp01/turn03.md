```python
import itertools
import sympy as s

Q = s.Rational
c, x, u, v = s.symbols("c x u v")
t, r = 1-c, 1/(1-c)
a, b = Q(1,8), 7*c/48
lo = lambda z: (z-3)/4
hi = lambda z: r*z/4 + 3*(r-1)/4
z5, z6 = -c/3-a, -c/3+b
X = [(z,lo(z)) for z in map(s.Integer, [-1,0,1])] + [(z,hi(z)) for z in (z5,z6)]
fac = lambda f: s.factor(s.cancel(f))

# Upper masses from E[v-lo(u)] and E[u(v-lo(u))].
P = [fac(3*w/(4*(hi(z)-lo(z)))) for z,w in
     [(z5,b/(a+b)), (z6,a/(a+b))]]
# Match residual mass and first two horizontal moments on {-1,0,1}.
m0 = 1-sum(P)
m1 = -sum(p*z for p,z in zip(P,(z5,z6)))
m2 = c-sum(p*z**2 for p,z in zip(P,(z5,z6)))
p = list(map(fac,[(m2-m1)/2,m0-m2,(m2+m1)/2]))+P

def positive_on_unit(f):
    n,d = s.fraction(fac(f.subs(c,x/(1+x))))
    if s.LC(s.Poly(d,x)) < 0:
        n,d = -n,-d
    return all(poly != 0 and all(k>=0 for k in s.Poly(poly,x).all_coeffs())
               for poly in (n,d))

for label,pi in zip(("L(-1)","L(0)","L(1)","Y(-a)","Y(b)"),p):
    assert positive_on_unit(pi)
    print(label,pi)
assert all(positive_on_unit(1+z) and positive_on_unit(1-z) for z in (z5,z6))

E = lambda f: fac(sum(pi*f(z,w) for pi,(z,w) in zip(p,X)))
mom = [E(f) for f in (lambda z,w:1,lambda z,w:z,lambda z,w:w,
                        lambda z,w:z*w,lambda z,w:z*z,lambda z,w:w*w)]
assert all(fac(l-h)==0 for l,h in zip(mom,[1,0,0,0,c,r*c/2]))
print("raw moments (1,u,v,uv,u²,v²):",mom)

# Here A=c=(rho-1)/rho and |u|<=1, so a single all-rate kernel suffices.
J = {(i,j):fac(r*p[i]*p[j]*(1+X[i][0]*X[j][0]))
     for i,j in itertools.combinations(range(5),2)}
assert all(k==0 or positive_on_unit(k) for k in J.values())
for i in range(5):
    for h,rate in enumerate((1,r)):
        load=sum(k*(X[i][h]-X[j if i==l else l][h])
                 for (l,j),k in J.items() if i in (l,j))
        assert fac(load-p[i]*rate*X[i][h])==0
print("exact balance all rates; zero pairs:",[ij for ij,k in J.items() if k==0])

gap = s.Poly((v-lo(u))*(hi(u)-v),u,v)
terms = {ij:fac(coeff) for ij,coeff in gap.terms() if ij not in [(1,0),(0,1),(1,1)]}
assert all(fac(terms[ij]-val)==0 for ij,val in
           [((0,0),9*(r-1)/16),((2,0),-r/16),((0,2),-1)])
print("side-slack after centring, in physical moments: (rho/16)*(9*c-A-8*B)")
print("rho=2 five masses:",[pi.subs(c,Q(1,2)) for pi in p])
```
