```python
from math import comb
from itertools import product

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def layers(n,e):
    return tuple(sum(a*C(n-4,j-k) for k,a in enumerate(e)) for j in range(n+1))

# Substitute y=(1-t)/(1+t) into 8*(1-2*N(y)/(1+y)^14).
def spectrum_totals(e):
    return tuple(8*(k==0)-sum(a*sum((-1)**i*C(j,i)*C(4-j,k-i)
                                      for i in range(k+1))
                              for j,a in enumerate(e)) for k in range(5))

profiles = []
for e0,e4 in product(range(2),repeat=2):
    for e1 in range(-10*e0,15-10*e0):
        s = 4-e0-e1-e4
        e3 = 15-e1-4*e4-2*s
        e = (e0,e1,s-e3,e3,e4)
        N = layers(14,e)
        if not all(0 <= v <= C(14,j) for j,v in enumerate(N)): continue
        assert sum(N)==4096 and sum((2*j-14)*v for j,v in enumerate(N))==14336
        A = spectrum_totals(e)
        assert A[:2]==(4,14)
        profiles.append((e,N,A))
print("Layer-feasible:",len(profiles))
for e,N,A in profiles:
    need = sum(map(abs,A[2:]))
    print(e, "level totals", A[2:], "minimum norm cost",need,
          "survives" if need<=34 and (34-need)%2==0 else "excluded")
```
