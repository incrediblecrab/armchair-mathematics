```python
from fractions import Fraction as F
from math import comb, prod

def weight(n):
    j = 0
    while n % 3 == 2:
        n //= 3
        j += 1
    return F((-1)**(n % 3), 2**(3**j))

for m in (1, 2):
    d = 3**m
    b = [prod((weight(i) for i in range(s)), start=F(1)) for s in range(d)]
    r = abs(b[-1]) * F(1, 2**d)
    # h = output residue minus input residue. The normalized residual
    # on this diagonal has magnitude |convolution coefficient|/(d*D[h]).
    D = {h: abs(b[h]) if h >= 0 else 3*abs(b[d+h])/r for h in range(1-d, d)}

    def lower(R):
        A = sum(comb(d-1,s)*abs(b[s])*R**s for s in range(d))
        B = sum(comb(d-1,s)/(abs(b[s])*R**s) for s in range(d))
        C = sum(dh*R**h for h,dh in D.items())
        return d/(4*A*B*C)

    def digitsum(s):
        return sum((s//3**j)%3-1 for j in range(m))

    u = [(F(1) if digitsum(s)>0 else F(0) if digitsum(s)<0 else F(1,2))
         for s in range(d)]
    assert sum(u) == F(d,2) and sum(x*x for x in u) <= F(d,2)
    U = max(abs(sum(u[s]*(1-u[s+h])*b[s+h]/b[s]
                    for s in range(d) if 0 <= s+h < d))/(d*dh)
            for h,dh in D.items())
    L,R = max((lower(F(R)),R) for R in range(1,9))
    print("d =",d,"R =",R,"exact lower =",L,"decimal =",float(L),
          "digit-majority upper =",U)
```
