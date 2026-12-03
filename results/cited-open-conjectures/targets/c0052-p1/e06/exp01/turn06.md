```python
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd, lcm
import sympy as S

# Can the doubleton obstruction respect the actual Y,Z symmetry?
# At (X,Y,Z)=(-L,0,L)+O(1) the two mirror factors stay nonzero,
# so symmetrizing the input should preserve a local obstruction.
s,c = S.symbols("s c")
def limiting(p,q):
    R = p*(p-1)*(s-1)**2+2*p*q*(s*s-1)+q*(q-1)*(s+1)**2
    g = 2*(s+c)*R+(s*s-1)*(p*(s-1)+2*q*(s+1))
    return S.Poly(S.discriminant(g,s),c)

def variations(f):
    seq=f.sturm()
    signs=[[int(S.sign(h.LC()))*(-1 if neg and h.degree()%2 else 1) for h in seq]
           for neg in (True,False)]
    return [sum(a!=b for a,b in zip(row,row[1:])) for row in signs],signs

def primitive_weights(ws):
    den=lcm(*(w.denominator for w in ws))
    vals=[int(w*den) for w in ws]
    g=gcd(*vals)
    return tuple(n//g for n in vals)

def example(p,q,C,L):
    # B=(X+Z)/2 and A evaluates, after normalization, to s+1.
    C=F(C)
    coords=tuple(S.Poly(s+k,s,domain=S.QQ) for k in (-1-L,C,-1+L))
    if C>1:
        alpha=(C-1)/(C+1+L)
        A=primitive_weights((alpha,1-alpha,F(0)))
    else:
        alpha=(1-C)/(L-1-C)
        A=primitive_weights((F(0),1-alpha,alpha))
    if min(A)<0:
        return
    B=(1,0,1)
    ws=[A,B,(A[0],A[2],A[1]),(1,1,0)]
    ms=[p,q,p,q]
    one=S.Poly(1,s,domain=S.QQ)
    lin=[sum((w*v for w,v in zip(W,coords)),one*0) for W in ws]
    assert lin[0]==S.Poly(sum(A)*(s+1),s,domain=S.QQ)
    assert lin[1]==S.Poly(2*(s-1),s,domain=S.QQ)
    X,Y,Z=coords
    total=X+Y+Z
    prodlin=reduce(lambda a,b:a*b,lin,one)
    H=(Y+Z)*prodlin**2
    for i,(W,m) in enumerate(zip(ws,ms)):
        A1=(X*(Y+Z)+3*Y*Z)*sum(W)+sum(
            (v*(total-v)*w for v,w in zip(coords,W)),one*0)
        H+=m*A1*(prodlin**2).exquo(lin[i])
        for j,(V,n) in enumerate(zip(ws,ms)):
            H+=2*X*Y*Z*(m*(n-int(i==j))*sum(W)*sum(V))*(
                (prodlin**2).exquo(lin[i]*lin[j]))
    H=H.clear_denoms(convert=True)[1].primitive()[1]
    vs,signs=variations(H)
    if H.degree()-(vs[0]-vs[1])>=2 and H.gcd(H.diff()).degree()==0:
        return ws,ms,H,vs,signs

candidates=[]
for n in range(10,18):
    for p in range(2,n-1):
        q=n-p
        if F(4,p)+F(1,q)>=1:
            continue
        d=limiting(p,q)
        grid=sorted({F(k,b) for b in (1,2,4,8) for k in range(-16*b,16*b+1)},
                    key=lambda x:(x.denominator,abs(x),x))
        good=[v for v in grid if d.eval(S.Rational(v))<0]
        if good:
            candidates.append((n,p,q,good[:4]))
print("first limiting obstructions (degree,p,q,offsets):",candidates[:5],flush=True)

for L in (4,8,16,32,64,128,256,512,1024,4096):
    for n,p,q,cs in candidates[:4]:
        for C in cs:
            if abs(C)>=L-2:
                continue
            result=example(p,q,C,L)
            if result:
                ws,ms,H,vs,signs=result
                print("SYMMETRIC STABLE INPUT: factors (X,Y,Z weights), powers",ws,ms)
                print("even prefix parity, r=2; line offsets, direction",(-1-L,C,-1+L),(1,1,1))
                print("after removing each line factor to exponent m-2, primitive coefficients ascending:",
                      H.all_coeffs()[::-1])
                print("squarefree residual degree, infinity variations, signs",H.degree(),vs,signs)
                print("full degree, real count including multiplicities:",
                      sum(ms)+1,sum(m-2 for m in ms)+vs[0]-vs[1])
                raise SystemExit
print("no finite symmetric witness in this construction")
```
