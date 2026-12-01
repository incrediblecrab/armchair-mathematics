```python
from math import comb, gcd
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

R, q = ring("q", sp.ZZ)
X = sp.Symbol("Q")

def gauss(n, z):
    T = [[1]]
    for j in range(1, n+1):
        T.append([1] + [T[j-1][i-1] + z**i*T[j-1][i]
                         for i in range(1,j)] + [1])
    return T

def table(p):
    U,V = gauss(10,q),gauss(10,p)
    F,out = {(0,0): [R.one]},{}
    for r in range(1,11):
        for j in range(r+1):
            k=r-j
            if j>8 or k>9:
                continue
            H=[R.zero]*(r+1)
            extra=[R.zero]*(r+1)
            for i in range(j+1):
                for h in range(k+1):
                    d=r-i-h
                    if not d:
                        continue
                    w=(-1)**(d+1)*U[j][i]*V[k][h]*q**((j-i)*h)
                    for n,v in enumerate(F[i,h]):
                        z=w*v
                        for e in range(d):
                            H[n+e]=H[n+e]+z
                        extra[n+d]=extra[n+d]+z
            F[j,k]=[v+w for v,w in zip(H,extra)]
            assert H.pop()==0 and H==H[::-1]
            assert H[0]==q**(comb(j,2)+j*k)*p**comb(k,2)
            D=r-1
            g=[]
            for n in range(D//2+1):
                g.append(H[n]-sum((v*comb(D-2*l,n-l) for l,v in enumerate(g)),R.zero))
            if r>=5 and j>=1 and k>=2:
                out[j,k]=g
    return out

def normalize(g):
    v=min(e for f in g for (e,) in f)
    c=0
    for f in g:
        for w in f.values():
            c=gcd(c,int(w))
    return c,v,[R.from_dict({(e-v,):w//c for (e,),w in f.items()}) for f in g]

def disc(g):
    if len(g)==3:
        a,b,c=g
        return b*b-4*a*c
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d
    a,b,c,d,e=g
    I=c*c-3*b*d+12*a*e
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    K=4*I**3-J**2
    assert all(v%27==0 for v in K.values())
    return R.from_dict({i:v//27 for i,v in K.items()})

def poly(f):
    return sp.Poly.from_dict({e:int(v) for e,v in f.items()},X,domain=sp.ZZ)

def positive_shift(f,u):
    coeffs=poly(f).shift(u).all_coeffs()
    return coeffs[-1]>0 and min(coeffs)>=0

peak={5:(613374768,1518153125),6:(16889151359322720,23833615739671609)}
cert,tail,threequarters=Counter(),Counter(),Counter()
failed=[]
for p in (2,3,5):
    for (a,b),raw in table(p).items():
        c,v,g=normalize(raw)
        D=disc(g)
        signs=tuple(bool(positive_shift(f,p)) for f in (g[0],g[-1],D))
        cert[a+b,signs]+=1
        if not all(signs):
            failed.append((a,b,p,signs))
        if a+b<=6:
            A,B,C=g
            num,den=peak[a+b]
            tail[a+b,bool(positive_shift(num*B**2-4*den*A*C,p**9))]+=1
            threequarters[a+b,bool(positive_shift(3*B**2-16*A*C,p))]+=1
        if (a,b,p) in ((3,2,3),(4,2,3)):
            print("symbolic winner (a,b,p)",(a,b,p),"Gamma common factor:",c,"* Q^",v)
            print("normalized Gamma ascending:",[str(sp.factor(poly(f).as_expr())) for f in g])
            print("normalized discriminant:",sp.factor(poly(D).as_expr()))
            print("normalized LC and discriminant at Q=p:",
                  [poly(f).eval(p) for f in (g[-1],D)],flush=True)
print("symbolic certificates (rank,(constant,LC,disc positive shifted coefficients)):",sorted(cert.items()))
print("not certified by first shift:",failed)
print("strict grid-maximum bound at Q>=p^9:",sorted(tail.items()))
print("strict 3/4 bound at Q>=p:",sorted(threequarters.items()))
```
