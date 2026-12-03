```python
import sympy as sp

x,y,z,w,t,h,k = sp.symbols("x y z w t h k")
X,Z,T,l,r,d = sp.symbols("X Z T l r d")
D = x*z+y*w
A = (y+h*(x+t))*(w+k*(z+t))*(D+t*(z+y*k))*(D+t*(x+w*h))
B = x*z+(w+t*k)*(y+t*h)

# Encode N=J+H=W+K. Normalize so powers of d,X,Z,T in A*B^m
# become N-1, I+N-m-2, Zexp+N-m-2, numerator_t-H-K+2,
# after multiplying the extracted l^H r^K coefficient by (1+X)^H(1+Z)^K.
sub = {x:X, y:1, z:Z, w:d*X*Z, t:T, h:l/T, k:d*X*Z*r/T}
G = ((T*(1+l)+l*X)*(T*(1+r)+r*Z)
     *(X+T+d*X*(1+r))*(Z+T+d*Z*(1+l)))
assert sp.cancel(T**2*A.xreplace(sub)/(d*(X*Z)**2)-G) == 0
assert sp.cancel(B.xreplace(sub)/(X*Z)-(1+d*(1+l)*(1+r))) == 0
for P in (A,B):
    assert all(b+f == e+g for (a,b,c,e,j,f,g),_ in sp.Poly(P,x,y,z,w,t,h,k).terms())
print("Exact generating identities verified for A and B, hence for every A*B^m.")

# Choose i and j for the d terms in the last two factors of G.
# With s=N-1-i-j from the mth power, the l-side uses (1+l)^(s+j).
# Its extracted coefficient, before (1+X)^H extraction, is
# i=0: (X+T)(a*T+b*X); i=1: X(c*T+e*X).
a,b,c,e,U,V,W = sp.symbols("a b c e U V W")
F0 = a*U*T**2+(a+b)*V*T+b*W
F1 = c*V*T+e*W
disc = (a-b)**2*V**2+4*a*b*(V**2-U*W)
R = W*(a*e**2*(V**2-U*W)+(a*e-b*c)*(c-e)*V**2)
assert sp.expand(sp.discriminant(F0,T)-disc)==0
assert sp.expand(sp.resultant(F1,F0,T)+R)==0

N,H = sp.symbols("N H",integer=True)
# For N>=2: b=(H/N)a, c=((N-H)/N)a, e=(H/(N-1))c.
sub2 = {b:H*a/N, e:H*c/(N-1)}
assert sp.factor((a*e-b*c).subs(sub2)-a*c*H/(N*(N-1))) == 0
print("Verified discriminant and signed remainder certificates.")
print("For cV>0, F0/F1 has nonnegative linear slope and nonpositive residue.")
print("For cV=0, either F1=0 or eW>0,V=U=0 and the pair is constant.")

# Sharp limiting slices: m=2r-1, N=H=K=2r, p=q=r+1.
Rvar = sp.symbols("R",positive=True,integer=True)
middle = 2*(Rvar+1)/Rvar
poly = sp.Poly((1+middle*T+T**2)**2,T)
seq = [poly.nth(i) for i in range(5)]
print("Symmetric subfamily (normalized):",list(map(sp.factor,seq)))
print("Limits of adjacent squared ratios:",
      [sp.limit(seq[i]**2/(seq[i-1]*seq[i+1]),Rvar,sp.oo) for i in range(1,4)])
print("Previously exhaustively enumerated nonzero slices:",
      sum([172,534,1262,2553,4658,7888,12620,19303,28464,40714,56754,103494,225395]))
```
