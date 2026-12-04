```python
from fractions import Fraction as F

def weight(n):
    j = 0
    while n % 3 == 2:
        n //= 3
        j += 1
    return F((-1)**(n % 3), 2**(3**j))

for m in range(1, 5):
    d = 3**m
    b = [F(1)]
    for s in range(d-1):
        b.append(b[-1]*weight(s))
    r = abs(b[-1])*F(1, 2**d)
    u = [F(0) if 2*s < d-1 else F(1,2) if 2*s == d-1 else F(1)
         for s in range(d)]
    assert sum(u) == F(d,2) and sum(x*x for x in u) <= F(d,2)
    res = [abs(sum(u[s]*(1-u[s+h])*b[s+h]/b[s]
                   for s in range(d-h)))/(d*abs(b[h])) for h in range(d)]
    assert res[0] == F(1,4*d) and not any(res[1:])
    res.append(F(0))
    for j in range(1,d):
        terms = [(r*b[s+j-d])/(b[s]*abs(b[j])) for s in range(d-j,d)]
        eps = F(1,2**(2*(d//3)))
        assert all(abs(v) <= eps for v in terms)
        res.append(abs(sum(u[s]*(1-u[s+j-d])*v
                           for s,v in zip(range(d-j,d),terms)))/(3*d))
    print("d =",d,"all k:",max(res),"nonzero k:",max(res[1:]),
          "wrap bound:",eps/3)
```
