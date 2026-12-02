```python
from functools import cache
from itertools import product
from math import comb
import numpy as np

# Same rank-5 truncation, now with arbitrary dimensions and independent
# field orders p,s. Put X=[d1-4]_p, Y=[d2-4]_s, both nonnegative integers.
types = [(i, h-i) for h in range(5) for i in range(h+1)]

@cache
def field(p):
    z = [sum(p**a for a in range(k)) for k in range(5)]
    fac = [1]
    for k in range(1,5):
        fac.append(fac[-1]*z[k])
    sub = [[fac[n]//(fac[k]*fac[n-k]) for k in range(n+1)] for n in range(5)]
    # [4]_p! times the ambient Gaussian coefficient, polynomial in p,X
    pop = []
    for X in range(9):
        row, num = [], 1
        for i in range(5):
            row.append(num*(fac[4]//fac[i]))
            if i < 4:
                num *= z[4-i]+p**(4-i)*X
        pop.append(row)
    return sub, pop, fac[4]

def weights(p,s):
    gp,gs = field(p)[0],field(s)[0]
    below = [[(n,gp[i][k]*gs[j][l],i+j-k-l)
              for n,(k,l) in enumerate(types[:m]) if k<=i and l<=j]
             for m,(i,j) in enumerate(types)]
    rows = []
    for x in (0,-1,1):
        C = [(-1)**h*sum(x**k for k in range(h+1)) for h in range(6)]
        F = [1]  # F=C^{-1}; H*=FA
        for m in range(1,len(types)):
            F.append(-sum(F[n]*N*C[g] for n,N,g in below[m]))
        rows.append([f*((-x)**(5-i-j)-C[5-i-j])
                     for f,(i,j) in zip(F,types)])
    return [(a,(h-16*a-c)//4,c) for a,c,h in zip(*rows)
            if not (h-16*a-c)%4]

def newton_axis(A,axis):
    V = A.swapaxes(0,axis)
    for k in range(1,V.shape[0]):
        V[k:] = V[k:] - V[k-1:-1]

# Normalize a,b,c by multiplying each by [4]_p! [4]_s!.
# In a term of type (i,j), the degree in p is at most
# (6-binomial(i,2)) + (4*i-binomial(i,2)) + binomial(i,2) <= 16.
# The same bound holds in s, and the total population degree is <=4.
shape = (33,33,9,9)
A = np.empty(shape,dtype=object)
for ip in range(33):
    p = ip+2
    P = field(p)[1]
    for js in range(ip+1):
        s = js+2
        S = field(s)[1]
        W = weights(p,s)
        assert len(W)==len(types)
        for X,px in enumerate(P):
            for Y,sy in enumerate(S):
                a=b=c=0
                for (i,j),(wa,wb,wc) in zip(types,W):
                    n=px[i]*sy[j]
                    a+=n*wa
                    b+=n*wb
                    c+=n*wc
                A[ip,js,X,Y]=b*b-4*a*c
        if js!=ip:
            A[js,ip,:,:]=A[ip,js,:,:].T

print("Scaled D at p=s=2, d1=d2=4:", A[0,0,0,0])
for axis in range(4):
    newton_axis(A,axis)
idx = list(np.ndindex(shape))
neg = [k for k in idx if A[k]<0]
pos = [k for k in idx if A[k]>0]
print("Newton coefficients in (p-2,s-2,X,Y), positive/zero/negative:",
      len(pos),A.size-len(pos)-len(neg),len(neg))
print("Least positive and constant:",min(A[k] for k in pos),A[0,0,0,0])
print("First negative entries:",[(k,A[k]) for k in neg[:6]])
print("Nonzero support degree bounds:",
      [max(k[i] for k in pos+neg) for i in range(4)],
      "population total",max(k[2]+k[3] for k in pos+neg))
```
