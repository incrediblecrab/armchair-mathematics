```python
import sympy as S
from functools import lru_cache

@lru_cache(None)
def bit(j,i):
    # Sparse column of B_j, including carry past the section boundary.
    m = 1 << j
    if not (i & m):
        return {i:S.Integer(1), i+m:S.Integer(1)}
    d = {i-m:S.Integer(-1), i:S.Integer(-1)}
    for t,b in bit(j+1,i-m).items():
        d[t] = d.get(t,0) + S.Rational(1,4)**m * b
    return d

def gram_gap(ds):
    # q(T)e0 = e0 + sum_{j<h} ds[j] e_(2^j).
    # Fresh coordinate m=2^h, k=m-1-deg q.
    h = len(ds)-1
    m = 1 << h
    k = m-1-(m//2 if h else 0)
    A = S.zeros(m,k+1)
    for i in range(k+1):
        A[i,i] = 1
        for j,d in enumerate(ds[:-1]):
            A[i,i] -= d
            for t,b in bit(j,i).items():
                assert t < m
                A[t,i] += d*b
    r = ds[-1]
    G = A.T*A + r*r*S.eye(k+1)
    b = A[0,:].T
    u = G.inv(method='DM')*b
    return 1-b.dot(u)

for label,seq in [
    ('sum=1, geometric',lambda j:S.Rational(1,2)**(j+1)),
    ('sum=1, telescoping',lambda j:S.Rational(1,(j+1)*(j+2))),
    ('harmonic',lambda j:S.Rational(1,j+1)),
    ('alternating harmonic',lambda j:S.Rational((-1)**j,j+1))]:
    print(label)
    for h in range(6):
        g = gram_gap([seq(j) for j in range(h+1)])
        print(h,g if h<=2 else (S.floor(10**8*g),S.ceiling(10**8*g),' / 10^8'))
```
