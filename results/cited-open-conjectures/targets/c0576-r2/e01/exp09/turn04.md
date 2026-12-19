```python
import sympy as S
q,d,v,x,y=S.symbols("q d v x y")
n=q*q+1
b=q+1
m=q*q+q+1
# Normalize u=1. An integral divisor may have u=1/2 when q is odd:
# gcd(q^2+1,q+1)=gcd(2,q+1). Certify Q(s)>=0 for every real s>=1/2.
# Write d=q-v. The flag conditions give c0+c2<=2v/q, 0<=cj<=1+1/q,
# c1<=1, and h_j=q(d-1)+(1-j)(1+d) >= -q*c_j.
Xlo=-2*n*(b+q*q)
checks=[]
# v<=q/2: sum N*c^2 <= n*(q+1)*(v+1); h_j<=n-(q+1)*v.
Vlo=n**3-n*(b**3+q*v**3)-n*(q+1)*(v+1)*(3*(n-(q+1)*v)+2*(q+1))
checks.append(("low v: V absorbs W,X,-6",
               (Vlo-12*n*n+4*Xlo-48).subs(v,q*y/(2*(1+y)))))
# v>=q/2, d>=2: h_j>=0. It is enough that W>=0 and W+2X>=24.
Wlo=3*n*(-2*n+b*b+q*(q/2)**2)
checks.append(("middle: W+2X-24",Wlo+2*Xlo-24))
# 1/2<=d<=2: h_j>=-q/2-3, and v>=q-2.
Wlo=3*n*(-2*n+b*b+q*(q-2)**2-m*(q/2+3)*(1+1/q))
checks.append(("high: W+2X-24",Wlo+2*Xlo-24))
# 0<=d<=1/2: tangent-line h1 constraint gives c1>=1-d. Thus
# c2<=(b-c1)/q<=1+d/q, while q*c2>=-h2 forces d>=1/q.
# Odd q: c0+c2<=2v/(q+1); even q: c0+c2<=2(v-c1)/q.
# Either way sum N*(cj-1)/n <= -q^2/(q+1).
# Also c0-c2>=-d-(1+2d)/q. Tangent at c=1 gives
# c(c+h)>=(1+h)+(2+h)(c-1). Sum using h_j=q(d-1)+(1-j)(1+d).
Wlo3n=(-2*n+b*b+q*(q-d)**2+m*(1+q*(d-1))
       +(q*(1-d)-2)*q*q/(q+1)-(1+d)*q*q*(d+(1+2*d)/q)/2)
checks.append(("boundary: W/(3n)",Wlo3n.subs(d,(1/q+y/2)/(1+y))))
checks.append(("boundary: X-12",Xlo+(2*q-3)*n*m*(q-3)/(2*q)-12))

# Prove signs on q>=N, 0<=y<=infinity by clearing positive denominators,
# substituting q=N+x, and checking every numerator coefficient.
for N in (8,12,16,24,32,48,64,96,128):
    res=[]
    for label,expr in checks:
        num,den=S.fraction(S.cancel(expr))
        P=S.Poly(num.subs(q,N+x),x,y)
        H=S.Poly(den.subs(q,N+x),x,y)
        assert min(H.coeffs())>0 and H.eval({x:0,y:0})>0
        res.append((label,min(P.coeffs()),P.eval({x:0,y:0})))
    print("q >=",N,"min coefficient / constant",[(z[1],z[2]) for z in res],flush=True)
    if all(z[1]>=0 for z in res):
        print("All five symbolic inequalities certified, including interval endpoints by continuity.")
        break
```
