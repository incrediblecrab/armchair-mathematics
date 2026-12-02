```python
from itertools import product, combinations_with_replacement
from collections import defaultdict
from math import comb

# For proper ranks T=(t1,...,tj), t0=0, the incidence inverse gives
# (-1)^(7+j) [6-tj]_x * product_i [ti-ti-1+1]_x per flag,
# where [n]_x=1+x+...+x^(n-1). Only degrees 0,1,2 are needed.
def flag_gamma(T):
    t = (0,) + T
    degrees = [b-a for a,b in zip(t,t[1:])] + [5-t[-1]]
    s = (-1)**(7+len(T))
    m = sum(d >= 1 for d in degrees)
    h0,h1,h2 = s,s*m,s*(comb(m,2)+sum(d >= 2 for d in degrees))
    return h0,h1-5*h0,h2-3*h1+5*h0

G = defaultdict(lambda: [0,0,0])
states = [w for w in product(range(4),repeat=3) if sum(w)<=5]
up = {v:[w for w in states if v!=w and all(x<=y for x,y in zip(v,w))]
      for v in states}
def walk(v,T,masks):
    g = G[masks]
    for i,z in enumerate(flag_gamma(T)):
        g[i] += z
    for w in up[v]:
        walk(w,T+(sum(w),),tuple(s | (1 if x==1 else 2 if x==2 else 0)
                                 for s,x in zip(masks,w)))
walk((0,0,0),(),(0,0,0))

def contract(X,Y,Z):
    out = [0,0,0]
    for (i,j,k),g in G.items():
        w = X[i]*Y[j]*Z[k]
        for n in range(3):
            out[n] += w*g[n]
    return tuple(out)

# Four nonnegative generators suffice for all row weights:
# W(p,q) = R + (u/2)P + p*v*V + lambda*L, u=p-2, v=q-3,
# 2*lambda = 9*u^2 + 6*p*u*v + p*(p-1)*v^2.
rays = [(1,6,11,24),(0,6,29,60),(0,1,3,7),(0,0,1,2)]
def check_row(p,q):
    u,v = p-2,q-3
    d = p*(p-1)*q*q//2
    mult = [2,u,2*p*v,9*u*u+6*p*u*v+p*(p-1)*v*v]
    assert tuple(sum(k*r[i] for k,r in zip(mult,rays)) for i in range(4)) == (
        2,2*p*q,2*(p+d),2*(p*q+2*d))
for p,q in product(range(2,10),range(3,12)):
    check_row(p,q)

# By trilinearity and branch permutation symmetry these are all cases.
print("ray triple: A, B, C, 2B-4A-C")
for inds in combinations_with_replacement(range(4),3):
    a,b,c = contract(*(rays[i] for i in inds))
    print("".join("RPVL"[i] for i in inds),a,b,c,2*b-4*a-c)
```
