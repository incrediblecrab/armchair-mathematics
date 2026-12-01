```python
from math import comb
from fractions import Fraction
from itertools import product

# E_s is the gamma polynomial of the ordinary Eulerian polynomial A_s.
K = 64
E = [None, [1]]
for s in range(1, 2*K+5):
    a = E[-1]
    E.append([(j+1)*(a[j] if j < len(a) else 0)
              + (2*s-4*j+2)*(a[j-1] if j else 0)
              for j in range((s+1-1)//2+1)])

def gamma(k,p,n):
    # For K0=chi^sgn, H*=(1-x) sum_{m>=1} x^(m-1) K0^m.
    # Incidence powers factor over blocks. Set y=(1+x)/(1-x), u=m/y,
    # z=x/(1+x)^2. After removing (1+x)^rank the block factors are
    # u(p*u+p-2)/2 and u(A*u^2+B*u+C+D*z)/12 for the line and plane.
    # The remaining Eulerian transform is u^s -> E_s(z).
    A,B,C,D = 2*n*(n-1),3*n*(n-3),(n-3)*(n-4),2*(n-3)*(n+2)
    g = [0]*(k+3)
    for i in range(k+1):
        v = comb(k,i)*3**i
        for j,h in enumerate((p-2,p)):
            for a,b,shift in ((A,2,0),(B,1,0),(C,0,0),(D,0,1)):
                w = v*h*a
                if w:
                    for l,e in enumerate(E[k+2+i+j+b]):
                        g[l+shift] += w*e
    den = 12*2**(k+1)
    assert all(t % den == 0 for t in g)
    return [t//den for t in g]

def basis(k):
    V = {(a,b):gamma(k,2+a,3+b) for a,b in product(range(2),range(3))}
    return [[sum((-1)**(a-i+b-j)*comb(a,i)*comb(b,j)*V[i,j][h]
                 for i in range(a+1) for j in range(b+1))
             for h in range(k+3)] for a,b in product(range(2),range(3))]

assert gamma(2,28,8) == [2268,441532,6481774,13654654,2404584]
assert basis(2)[-1] == [4,679,9217,18321,3078]

def sign_at(c,t):
    # Sign of c(-t), integer Horner.
    p,q = -t.numerator,t.denominator
    v,scale = c[-1],1
    for a in c[-2::-1]:
        scale *= q
        v = p*v+a*scale
    return (v>0)-(v<0)

def certify(k):
    B = basis(k)
    d = k+2
    assert all(c[0]>0 and c[-1]>0 for c in B)
    # Search only for the d-1 interior separators. 0 and infinity are free.
    target = -1
    cuts = []
    for i in range(-2*d-8, max(10,2*d.bit_length()+3)):
        # Roots close to zero are sparse on the logarithmic scale.
        step = max(8, 2*d//max(1,-i))
        unit = Fraction(2**max(i,0),2**max(-i,0)*step)
        for j in range(step,2*step):
            t = j*unit
            if all(sign_at(c,t)==target for c in B):
                cuts.append(t)
                target = -target
                if len(cuts)==d-1:
                    return cuts
    return cuts

for k in list(range(2,21))+[24,32,40,48,64]:
    cuts = certify(k)
    print("k",k,"common interior separators",len(cuts),"of",k+1,
          "cuts" if k in (5,8) else "extremes",
          [str(t) for t in (cuts if k in (5,8) else cuts[:1]+cuts[-1:])],
          flush=True)
```
