```python
from math import comb
from fractions import Fraction

a,b,c,d,e,f = [tuple(int(i == j) for i in range(6)) for j in range(6)]
zero = (0,)*6

def shift(P, u, sign=1):
    return [tuple(x+sign*y for x,y in zip(t,u)) for t in P]

p03 = shift([zero, tuple(x+y for x,y in zip(a,b))], c, -1)
p02 = shift([zero]+p03, b, -1)
p24 = shift([zero,c], b, -1)
p05 = shift([a,e], d, -1)
p35 = shift(p03+p05, a, -1)
p26 = shift(shift(p02,d)+shift(p24,e), a, -1)
p27 = shift(p02+shift(p26,f), e, -1)
p28 = shift(p02+p27, f, -1)
p57 = shift(p05+[f], e, -1)

def face(P):
    aa,bb = min(x[0] for x in P),min(x[1] for x in P)
    Q = [x[2:] for x in P if x[:2] == (aa,bb)]
    assert Q
    return (aa,bb),Q

def multiply(P, terms):
    Q = {}
    for (i,j,l,z),v in P.items():
        for I,J,L,Z in terms:
            x = (i+I,j+J,l+L,z+Z)
            Q[x] = Q.get(x,0)+v
    return Q

# Both coordinate minima must be attained on every factor. Therefore
# multiplying these exposed faces is exact, regardless of the powers.
faces = list(map(face,(p27,p28,p35,p57)))
assert [v[0] for v in faces] == [(-1,-1),(-1,-1),(-1,0),(0,0)]
print("Ptolemy faces, exponents (c,d,e,f) on 27,28,35,57:",faces)

# The predicted face of F after stripping a^(-m-3)b^(-3) is
# d^3 e^(-3-k) f^r (1+c)^3 (1/c+e/d)^(m+3) (f+e/d)^k.
for m in (24,30):
    T = m+3
    S = T//2
    for r,v in ((1,2),(3,0)):
        P = {(0,0,0,0):1}
        for z,n in enumerate((r,v,m)):
            for _ in range(n):
                P = multiply(P,faces[z][1])
        for k in range(1,65):
            P = multiply(P,faces[3][1])
            if k not in (2,12,64):
                continue
            assert len(P) == 4*(T+1)*(k+1)
            for h in range(k+1):
                for i in range(T+1):
                    N = i+h
                    scale = comb(k,h)*comb(T,i)
                    for j in range(4):
                        assert P[i-T+j,3-N,N-3-k,r+k-h] == scale*comb(3,j)
            u = k//2
            N = u+S
            q,dq,eq,fq = S-m-1,3-N,N-3-k,r+k-u
            triple = tuple(P[q,dq,eq,fq+j] for j in (-1,0,1))
            L,M,R = triple
            ratio = Fraction(M*M,L*R)
            limit = 3*Fraction(S+2,S)
            assert ratio == limit*Fraction(u+1,u)**2
            c_triple = tuple(P[-m-2+j,3,-3-k,r+k] for j in (-1,0,1))
            assert c_triple == (1,3,3)
            print((r,v,m,k), "07 center",(-m-3,-3,q,dq,eq,fq),
                  "07 triple" if k==2 else "07 ratio",triple if k==2 else ratio,
                  "limiting ratio",limit,"14 triple",c_triple,flush=True)
```
