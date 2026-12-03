```python
from itertools import combinations, product
from fractions import Fraction
import numpy as np

def points2():
    X = [np.zeros(8, dtype=np.int64), np.array([16]+[0]*7, dtype=np.int64)]
    edges = [(0,1)]
    axis = 0
    for amplitude in (4,1):
        edges1 = []
        for u,v in edges:
            axis += 1
            s = (X[v]-X[u])//4
            w = np.zeros(8, dtype=np.int64)
            w[axis] = amplitude
            a,t,b,z = range(len(X),len(X)+4)
            X += [X[u]+s,X[u]+2*s+w,X[u]+3*s,X[u]+2*s-w]
            edges1 += [(u,a),(a,t),(t,b),(a,z),(z,b),(b,v)]
        edges = edges1
    return np.array(X)

X = points2()
def sqdist(X):
    return ((X[:,None,:]-X[None,:,:])**2).sum(axis=2)
Q = sqdist(X)
Y = np.column_stack((X[:,:2],X[:,2:].sum(axis=1)))
T = sqdist(Y)
pairs = list(combinations(range(30),2))
ratios = [(Fraction(int(T[i,j]),int(Q[i,j])),i,j) for i,j in pairs]
lo,hi = min(ratios),max(ratios)
print("rank-3 map min/max squared ratio and witnesses:",lo,hi,
      "normalized squared distortion:",hi[0]/lo[0])

# Certify rank > 2 on four vertices by testing positive definiteness at
# all corners of the squared-distance box, then applying convexity.
four = np.array(list(combinations(range(30),4)))
ij = list(combinations(range(4),2))
six = np.array([Q[four[:,i],four[:,j]] for i,j in ij]).T
def certify(six,num,den):
    ok = np.ones(len(six), dtype=bool)
    for mult in product((den,num),repeat=6):
        a,b,c,d,e,f = (six*np.array(mult)).T
        g,h,j = a+b-d,a+c-e,b+c-f
        # The doubled anchored Gram has diagonal 2a,2b,2c and
        # off-diagonal entries g,h,j.
        ok &= (4*a*b-g*g > 0) & (
            8*a*b*c+2*g*h*j-2*a*j*j-2*b*h*h-2*c*g*g > 0)
    return ok
for factor in map(Fraction,['5/4','3/2','7/4','2','9/4','5/2','3']):
    ok = certify(six,factor.numerator,factor.denominator)
    four,six = four[ok],six[ok]
    print("squared distortion",factor,"certified nonplanar quadruples",len(four))
    if not len(four):
        break
    print("  example vertices",four[0].tolist(),"squared distances / (1/256)",six[0].tolist())
```
