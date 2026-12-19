```python
from math import comb, factorial
from fractions import Fraction

def mul(P, c):
    return [c*P[0]] + [x+c*y for x,y in zip(P,P[1:])] + [P[-1]]

def divide(P, c):
    Q = [0]*(len(P)-1)
    v = P[-1]
    for k in reversed(range(len(Q))):
        Q[k] = v
        v = P[k]-c*v
    assert v == 0, ("nonzero remainder", c)
    return Q

def certify(p, q):
    s = p+q
    h = s+6
    D = 4*s+10
    left = [comb(i+p,p) for i in range(D+4)]
    right = [comb(i+q,q) for i in range(D+4)]

    def S(t):
        M = t+2
        a=b=c=d=e=f=s0=s1=s2=s3=0
        for x in range(M+1):
            w = left[M-x]*right[x]
            x2 = x*x
            a += w*(x*s0-s1)
            b += w*(x2*s0-s2)
            c += w*(x2*x*s0-s3)
            d += w*x*(x*s1-s2)
            e += w*x*(x2*s1-s3)
            f += w*x2*(x*s2-s3)
            s0 += w
            s1 += w*x
            s2 += w*x2
            s3 += w*x2*x
        return a*f-b*e+c*d

    # Reconstruct the unrestricted degree-D polynomial first. No root
    # multiplicities or reflection symmetry are assumed in interpolation.
    row = [S(t) for t in range(D+2)]
    S1 = row[1]
    delta = []
    for _ in range(D+1):
        delta.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    assert row == [0] and delta[-1] > 0
    P = [delta[-1]]
    scale = 1
    for k in reversed(range(D)):
        P = mul(P,-k)
        scale *= k+1
        P[0] += scale*delta[k]
    assert scale == factorial(D) and sum(P) == scale*S1 and P[0] == 0
    linear = Fraction(P[1],scale*S1)
    for i in range(1,p+1):
        linear *= Fraction(i+3,i+q+3)

    if min(P) < 0:
        full = P[:]
        for i in range(1,p+1):
            for j in range(1,q+1):
                full = mul(full,i+j+2)
        for k,c in enumerate(full):
            if c < 0:
                print("COUNTEREXAMPLE p,q,power,coefficient:",
                      p,q,k,Fraction(c,sum(full)),flush=True)
                raise SystemExit

    for k in range(h+1):
        P = divide(P,k)
    for k in range(2,h-1):
        P = divide(P,k)
    # Strip P(0) and divide by t(t+h) to extract successive coefficients.
    Q = []
    while len(P)>1:
        Q.append(P[0])
        P = divide(P[1:],h)
    Q.append(P[0])
    assert len(Q)==s+1 and min(Q)>0, (p,q,"reduced polynomial not strictly positive")
    return linear

grid = [(p,q) for q in range(2,41) for p in range(1,q)]
extra = [(1,48),(12,48),(47,48),(1,80),(20,80),(79,80),
         (1,128),(32,128),(127,128),(1,200),(199,200)]
L = {}
for p,q in grid+extra:
    L[p,q] = certify(p,q)
    if (p,q) in [(1,2),(9,10),(19,20),(29,30),(39,40)]:
        print("p,q,degree,linear:",p,q,(p+4)*(q+4)-6,L[p,q],flush=True)
    if (p,q) in extra:
        print("degree-certified extra:",p,q,(p+4)*(q+4)-6,flush=True)
print("certified shapes:",len(L),"strictly positive nonconstant coefficients:",
      sum((p+4)*(q+4)-6 for p,q in L))
for dp,dq in [(1,0),(0,1)]:
    adjacent = [(a,L[p+dp,q+dq]) for (p,q),a in L.items()
                if q<=40 and q+dq<=40 and (p+dp,q+dq) in L]
    print("grid increment",dp,dq,"strict linear decreases:",
          sum(b<a for a,b in adjacent),"of",len(adjacent))
```
