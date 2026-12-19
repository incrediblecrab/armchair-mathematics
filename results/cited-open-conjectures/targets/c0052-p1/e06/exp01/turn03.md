```python
import sympy as S

# Seek a structural obstruction at X=0, Y=-1, Z=1. In even input
# parity the reduced doubleton operator is
# T(P)=(Y+Z)P+[X(Y+Z)+3YZ]LP+sum_j X_j(S-X_j)P_j+2XYZ L^2 P,
# where L=sum_j partial_j and S=X+Y+Z.
s = S.symbols("s")
p,q = 45,36
a,b = S.Rational(8,9),S.Integer(0)
ca,cb = 4-a,4-b
R = S.expand(p*(p-1)*(s-1)**2 + 2*p*q*(s*s-1) + q*(q-1)*(s+1)**2)
assert R.subs(s,0)==0
c = (p*ca+q*cb)/(2*R.diff(s).subs(s,0))
g = S.Poly(2*(s+c)*R + (s*s-1)*(p*ca*(s-1)+q*cb*(s+1)),s)
print("limiting cubic: c, polynomial, discriminant",c,g.as_expr(),g.discriminant())
print("limiting cubic at 0: value, derivative, second derivative",
      g.eval(0),g.diff().eval(0),g.diff().diff().eval(0))

def cert(f):
    seq=f.sturm()
    signs=[[int(S.sign(h.LC())*(-1 if neg and h.degree()%2 else 1)) for h in seq]
           for neg in (True,False)]
    V=[sum(a!=b for a,b in zip(row,row[1:])) for row in signs]
    return V, f.gcd(f.diff()).degree(), signs

for den in (16,64,256,1024,4096,65536):
    eps=S.Rational(1,den)
    x=eps*(s+c)
    coords=(x,x-1,x+1)
    tot=sum(coords)
    def weights(wx,shift):
        dz=eps*(shift-c)
        return (wx,(1-wx-dz)/2,(1-wx+dz)/2)
    A,B=weights(a,1),weights(b,-1)
    assert min(A+B)>=0 and sum(A)==sum(B)==1
    la,lb=[S.expand(sum(w*v for w,v in zip(W,coords))) for W in (A,B)]
    assert la==eps*(s+1) and lb==eps*(s-1)
    X,Y,Z=coords
    def first(W):
        return X*(Y+Z)+3*Y*Z+sum(w*v*(tot-v) for w,v in zip(W,coords))
    # Exactly divide T((A.X)^p (B.X)^q) by la^(p-2) lb^(q-2).
    H=(Y+Z)*la**2*lb**2+p*first(A)*la*lb**2+q*first(B)*la**2*lb
    H+=2*X*Y*Z*(p*(p-1)*lb**2+2*p*q*la*lb+q*(q-1)*la**2)
    H=S.Poly(H,s,domain=S.QQ).clear_denoms(convert=True)[1].primitive()[1]
    V,gd,signs=cert(H)
    print("epsilon",eps,"quintic degree, variations, gcd degree",H.degree(),V,gd)
    if V[0]-V[1]<H.degree():
        print("weights A,B",A,B,"line",coords)
        print("primitive quintic ascending",H.all_coeffs()[::-1])
        print("Sturm signs at -inf,+inf",signs,"quintic at -1,+1",H.eval(-1),H.eval(1))
        print("full degree, real count with multiplicity",
              p+q-4+H.degree(),p+q-4+V[0]-V[1])
        break
```
