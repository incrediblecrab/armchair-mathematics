```python
import sympy as s

q,n,L,I,p,t = s.symbols("q n L I p t")
a,b,c = n-1,L-1,I-n-L+1
u = q*q+q+1
C01 = q**5*(q+1)+a*q**3*(q+1)+b*(q**6+q**5+q*q+q-1)+c*q*(q+1)
A0 = c*(q-1)**2*(q+1)*(q*q+1)*u
B0 = a*q**3*(q**4+q**3+q*q-q-1)+b*(q**7+q**5-q*q-q+1)+c*u*(q**4+q**3+q-2)
A1 = c*q**4*(q-1)*u
B1 = a*q**4*(q**3+q*q+q-1)+b*q*q*(q**5+q**3+q-1)+c*(q**3+q-1)*(q**3+2*q*q+q+1)
Ap = c*q**3*(p+q**4-q-1)
Bp = (a*q**3*(p+q**4+q**3+q*q-q-1)+b*q*(p*q*q+p+q**6+q**4-q-1)
      +c*(p*q+p+q**6+2*q**5+2*q**4+2*q**3-q*q-q-1))
Cp = q**5*(q+1)+a*q**3*(q+1)+b*q*(q+1)*(q**4+1)+c*q*(q+1)

def summary(f, k=2):
    v = s.Poly(s.expand(f).subs(q,t+k),t)
    return (v.degree(), min(v.all_coeffs()), v.TC())

# For E=2(qB-2A-q²C), first substitute L<=I/2.
# Then I<=min(n(n-1),n(q+1)).  The first resulting lower bound
# is concave in n; the second is linear.  Their common endpoint is q+2.
for name,A,B,C in [("empty",A0,B0,C01),("one",A1,B1,C01),
                    ("two",Ap.subs(p,2),Bp.subs(p,2),Cp),
                    ("all",Ap.subs(p,q+1),Bp.subs(p,q+1),Cp)]:
    D=s.expand(2*(q*B-2*A-q*q*C))
    w=s.expand(D.subs(L,I/2))
    w1=s.expand(w.subs(I,n*(n-1)))
    w2=s.expand(w.subs(I,n*(q+1)))
    tests=[-D.coeff(L),-w.coeff(I),w1.subs(n,3),w1.subs(n,q+2),w2.coeff(n)]
    print(name,"(degree,min shifted coeff,constant) at q=2+t:",
          [summary(f) for f in tests])
    print("q=4+t:",[summary(f,4) for f in tests])
    for key,f in zip(("minus dL","minus dI","n=3","n=q+2","slope"),tests):
        print(key, s.factor(f))
    full={n:u,L:u,I:(q+1)*u}
    Jfull=s.factor((4*A*C/B**2).subs(full,simultaneous=True))
    print("full-plane limiting J",s.limit(Jfull,q,s.oo))
```

