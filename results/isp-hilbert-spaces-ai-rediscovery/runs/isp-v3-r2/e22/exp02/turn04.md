```python
from fractions import Fraction as F
from math import sqrt

def weight(n):
    j = 0
    while n % 3 == 2:
        n //= 3
        j += 1
    return F((-1)**(n % 3), 2**(3**j))

# Entries encode (real + i*imag)/N. Embed a three-entry transition
# between a zero prefix and a one suffix.
for d, N, triple in [(3, 20, [(2,-5),(10,10),(18,-5)]),
                     (9, 18, [(-2,0),(9,0),(20,0)])]:
    pad = (d-3)//2
    v = [(0,0)]*pad + triple + [(N,0)]*pad
    assert 2*sum(a for a,b in v) == d*N and sum(b for a,b in v) == 0
    assert 2*sum(a*a+b*b for a,b in v) <= d*N*N
    B = [F(1)]
    for s in range(d-1):
        B.append(B[-1]*weight(s))
    r = abs(B[-1])*F(1,2**d)
    res2 = {}
    for h in range(1-d,d):
        re = im = F(0)
        for s,(a,b) in enumerate(v):
            if 0 <= s+h < d:
                c,e = v[s+h]
                z = B[s+h]/B[s]
                re += z*(a*(N-c)-b*e)
                im += z*(b*(N-c)+a*e)
        D = abs(B[h]) if h >= 0 else 3*abs(B[d+h])/r
        res2[h] = (re*re+im*im)/(d*N*N*D)**2
    h = max(res2,key=res2.get)
    print("d =",d,"extremal h =",h,"max residual squared =",res2[h],
          "max residual =",sqrt(res2[h]))
```
