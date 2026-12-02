```python
from collections import defaultdict
from math import comb, prod

def apply_S(f, i, j, m):
    # Conjugating 2*t_a*d/dt_a+1 by the geometric series gives
    # D_a = x_a + (x_a**2-1)*d/dx_a, x_a=(1+t_a)/(1-t_a).
    out = defaultdict(int)
    for k, v in f.items():
        for a, w in ((i, m), (j, m+1)):
            n = k[a]
            out[k[:a]+(n+1,)+k[a+1:]] += w*(n+1)*v
            if n:
                out[k[:a]+(n-1,)+k[a+1:]] -= w*n*v
    return out

def differential_certificate(m, r):
    A, s = 2*m+1, 2*m*r
    f = {(0,)*r: 1}
    lower = [1]
    den = 1
    for i in range(r):
        j = (i+1) % r
        for q in range(1, 2*m, 2):
            # Paired factors of the stars-and-bars count: (S**2-q**2)/(A**2-q**2).
            C = A*A-q*q
            h = apply_S(apply_S(f,i,j,m),i,j,m)
            for k,v in f.items():
                h[k] -= q*q*v
            f = h
            den *= C
            lower = [C*a+4*q*q*b for a,b in zip(lower+[0],[0]+lower)]
    diag = [0]*(s//2+1)
    for k,v in f.items():
        d = s-sum(k)
        assert d >= 0 and d%2==0
        diag[d//2] += v
    # x**(s-2j) contributes (1-4u)**j after dividing h* by (1+t)**s.
    g = []
    for i in range(s//2+1):
        a = (-4)**i*sum(comb(j,i)*diag[j] for j in range(i,len(diag)))
        assert a%den==0
        g.append(a//den)
    assert g[0]==1 and g[1]==r*(comb(3*m,2*m)*comb(3*m+1,2*m)-(4*m+1))
    assert all(x*den >= y > 0 for x,y in zip(g,lower))
    print("m,r",m,r,"all",len(g),"gamma coefficients meet positive lower bound;",
          "first,second,top",g[0],g[1],g[-1],flush=True)

for m,r in [(4,3),(4,4),(5,4),(7,3),(9,3)]:
    differential_certificate(m,r)
```
