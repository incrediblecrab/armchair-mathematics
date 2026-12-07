```python
import sympy as S
r,z,A,w=S.symbols("r z A w",real=True)
Q=S.Rational
fac=S.factor
def positive_from_four(expr):
    n,d=S.fraction(S.cancel(expr.subs(r,4+w)))
    a,b=[S.Poly(p,w).all_coeffs() for p in (n,d)]
    if b[-1]<0: a,b=[-v for v in a],[-v for v in b]
    assert a[-1]>0 and b[-1]>0 and all(v>=0 for v in a+b), (n,d)

# Retain the two cross-leaf cuts suggested by the high-rate scout, but
# parameterize the moving rail endpoint so that both roots are rational.
s0,s1=Q(1,2),Q(7,5)
L=Q(2,3); b=Q(6,5)
H=6*(4*r+1)/(5*(4*r+3))
l=(2*r-3)/(3*(r-1))
def fg(k,z):
    if k==1: return ((3-r)*z+2*r-3)/2, ((1-r)*z+2*r-1)/2
    return ((3*r-1)*z+1-2*r)/2, (3*(r-1)*z+3-2*r)/2
def D(k,z,y):
    f,g=fg(k,z)
    return fac(2*(y*f-z*g))
c=fac((2*r-3)*H/((r-1)*b))
print("original rails [1/2,7/5], [2/3,H], H =",H)
print("extremal polynomials:",D(1,z,L),D(1,z,H))
assert fac(D(1,z,L)-(r-1)*(z-l)*(z-2))==0
assert fac(D(1,z,H)-(r-1)*(z-b)*(z-c))==0
for e in (l-s0,1-l,b-1,s1-b,c-s1,2-s1,H-1,
          1/s0+1/L-2,2-1/s1-1/H):
    positive_from_four(S.sympify(e))

# Lower extreme requires D(s_min,L)<=0, upper D(s_max,H)>=0.
# Reciprocal secants on the resulting [l,b] and [L,H] must sum to >=2.
gap=fac((l+b-1-3*A)/(l*b)+(L+H-1+A)/(L*H)-2)
amax=fac(S.solve(gap,A)[0]); B=fac(1-3*amax)
positive_from_four(-gap.diff(A))
print("secant gap",gap)
print("Amax",amax,"B",B)
def weights(a,b,m):
    return (fac((b-m)/(2*a*(b-a))),fac((m-a)/(2*b*(b-a))))
p=weights(l,b,1+3*amax)+weights(L,H,1-amax)
X=[S.Matrix([v-1,k*v-2]) for k,v in [(1,l),(1,b),(3,L),(3,H)]]
J={(0,2):fac(p[0]*fg(1,l)[1]/L),(1,3):fac(p[1]*fg(1,b)[1]/H)}
J[2,3]=fac((p[3]*fg(3,H)[0]-H*J[1,3])/(H-L))
for v in (*p,*J.values(),amax,B):
    positive_from_four(v)
assert fac(sum(p)-1)==0
for i,x in enumerate(X):
    f=-p[i]*S.diag(1,r)*x
    for (a,h),v in J.items():
        if i==a:f+=v*(x-X[h])
        if i==h:f+=v*(x-X[a])
    assert all(fac(v)==0 for v in f)
assert all(fac(sum(pi*x[j]**2 for pi,x in zip(p,X))-m)==0 for j,m in enumerate((amax,B)))
# Definition 8.1: l,b are roots from the original vertices x2(L),x2(H).
for i,j in [(0,2),(1,3)]:
    assert fac(S.Matrix.hstack(X[i]-X[j],S.diag(1,r)*X[i]).det())==0
print("masses",p)
print("cables",J)
print("r=4: H,Amax,B,masses,cables",
      [S.cancel(v.subs(r,4)) for v in (H,amax,B,*p,*J.values())])
print("All polynomial signs and balances verified for every r>=4.")
```
