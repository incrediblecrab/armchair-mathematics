```python
from math import comb
from fractions import Fraction

def affine_flags(q, m):
    N1 = q**4
    N2 = q**3*(q**3+q**2+q+1)
    N3 = q**2*(q**2+1)*(q**2+q+1)
    a = [0]*8
    a[0] = 1
    a[1] = N1+m
    a[2] = N2+N1*m+comb(m,2)
    a[4] = N3+N1*comb(m,2)+comb(m,3)
    a[3] = q*N2+2*N1*m+2*comb(m,2)
    a[5] = q*q*N3+m*q*q*(q*q+1)+3*N1*comb(m,2)+3*comb(m,3)
    a[6] = (q*q+q)*N3+m*q**4*(q*q+1)+3*N1*comb(m,2)+3*comb(m,3)
    a[7] = q*(q*q+q)*N3+2*m*q**4*(q*q+1)+6*N1*comb(m,2)+6*comb(m,3)
    return a

def negative_zeta(a, r, m):
    return sum((-1)**(r+k+1)*sum(v for s,v in enumerate(a) if s.bit_count()==k)
               *comb(m+k,k+1) for k in range(r))

for q in [3,5,11,47,97,512,10007]:
    for m in [(q*q+1)//2, q*q+q+1]:
        a=affine_flags(q,m)
        C=[negative_zeta(a,4,j) for j in range(1,21)]
        ratios=[Fraction(C[j]**2,C[j-1]*C[j+1]) for j in range(1,len(C)-1)]
        print("affine",q,m,"min dual-zeta LC ratio",float(min(ratios)),
              "first C:",C[:3])
```

