```python
from math import prod
from functools import lru_cache
from sympy import ZZ
from sympy.polys.rings import ring

# Try a direct coefficient certificate, without interpolation or sampling q.
# q=2+s, q^n=q^7(1+z), q^(2-c)=v/(1+v); c=2 is the v=infinity endpoint.
R, s, z, v = ring("s,z,v", ZZ)
q, L = 2+s, 1+v
Q = [q**i for i in range(8)]
Y, Wnum = Q[7]*(1+z), Q[5]*(1+z)*v

def product(factors):
    return prod(factors, start=R.one)

den = {(i,j):product(Q[j]-Q[h] for h in range(i,j))
       for j in range(1,7) for i in range(j)}
D = den[0,6]

@lru_cache(None)
def numerator(j,l):
    if not j:
        return L**6
    first = L**j*product(Y-Q[h] for h in range(j))
    removed = product(Wnum-Q[h]*L for h in range(j))
    return L**(6-j)*(first-removed)*product(Y-Q[h] for h in range(j,l))

groups = {}
for m in range(64):
    r = [i+1 for i in range(6) if m & (1<<i)]
    jl = (r[0],r[-1]) if r else (0,0)
    scale = D.exquo(product(den[i,j] for i,j in zip([0]+r,r)))
    row = groups.setdefault(jl,[R.zero]*4)
    for S in range(32):
        T = 63^S
        if not (S & (S<<1)) and (m & T)==m:
            row[S.bit_count()] += (-1)**(T.bit_count()-m.bit_count())*scale

g = [sum((row[k]*numerator(*jl) for jl,row in groups.items()),R.zero)
     for k in range(4)]
D0 = D.get((0,0,0),0)
for a,b,sign in [(0,1,1),(1,2,-1),(2,1,1),(12,1,-1)]:
    # P = sign * b^3 * D(q) * (1+v)^6 * Gamma(-(q-1)a/b).
    P = sign*sum((b**(3-k)*(a*(1-q))**k*g[k] for k in range(4)),R.zero)
    endpoints = [int(P.get((0,0,i),0)) for i in (0,6)]
    print("probe",a,b,"sign",sign,
          "degrees",tuple(max(m[i] for m in P) for i in range(3)),
          "positive/negative monomials",sum(x>0 for x in P.values()),
          sum(x<0 for x in P.values()),
          "constant and v^6 endpoint coefficients",endpoints,
          "endpoint coefficients / D(2)",[divmod(x,int(D0)) for x in endpoints],
          flush=True)
```

