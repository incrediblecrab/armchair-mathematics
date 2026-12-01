```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import sympy as s
t=s.symbols('t')
def u(k):
    return sum((-t)**j*comb(k-j,j) for j in range(k//2+1))
@lru_cache(None)
def aug(k,n):
    if not k:return 1
    return s.expand(sum((-1)**(k-i+1)*u(k-i)*comb(n,i)*aug(i,i) for i in range(k)))
for k in range(3,10):
    print("rank",k+1)
    for v in [-1] if k<6 else [-1,-2,-3]:
        seq=[-s.sympify(aug(k,n)).subs(t,v) for n in range(k,2*k+3)]
        dif=[seq[0]]
        for j in range(k-1):
            seq=[b-a for a,b in zip(seq,seq[1:])];dif.append(seq[0])
        print(v,dif)
print('binary defect',2938**2-4*630*858,Fraction(2938**2-4*630*858,2938**2))
```



