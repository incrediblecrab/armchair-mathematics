```python
from math import comb
from itertools import product

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def profiles(m):
    # q(z)=sum c_k*z^k is the biased mean; q(0)=0.
    # Inversion: sum a_j*t^j = sum c_k*(1-t)^k*(1+t)^(m-k).
    M = [[sum((-1)**i*C(k,i)*C(m-k,j-i) for i in range(k+1))
          for k in range(1,5)] for j in range(m+1)]
    sizes = [C(m,j) for j in range(m+1)]
    for u,v in product([-1,1], repeat=2):
        for r,s in product(range(m+1), repeat=2):
            # q(1)=u, q(-1)=v; A=q'(1), B=q'(-1).
            A,B = u*r,-v*s
            d = (3*(u-v)-A-B, 4*(u+v)-A+B,
                 A+B-u+v, A-B-2*(u+v))  # 4*c_k
            if 2*d[0] < 17:
                continue
            h = []
            for row,sz in zip(M,sizes):
                h8 = 4*sz + sum(t*b for t,b in zip(row,d))
                if h8 % 8 or not 0 <= h8 <= 8*sz:
                    break
                h.append(h8//8)
            else:
                yield (d, tuple(h))

# For m<=3, L<=E|sum X_i|<=sqrt(m)<2.
for m in range(4,26):
    rows = list(profiles(m))
    print(m, len(rows), sorted(set(d[0] for d,h in rows)),
          [(d,h) for d,h in rows[:1]])
```
