```python
from math import comb
from itertools import product
from functools import cache

# Independent computation from Definitions 2.4, 2.8, 3.1.
# Put Z=zeta^sgn, V=(zeta^rev)^sgn. The dual kernel is V^{-1} Z,
# so H* = K^{-1} V with K=(Z-xV)/(1-x).
# K_ST=(-1)^d [d+1]_x. For x=p/q let
# U(F)=(-1)^r q^r (K^{-1})_{0F}(p/q), where r=rk(F).
# Then U(0)=1 and U(F)=-sum_{G<F} J_{r-rk(G)} U(G),
# where J_d=sum_{i=0}^d p^i q^(d-i). Eliminating the rank-7 top gives
# q^6 H*(p/q) = sum_{F proper} J_{6-rk(F)} U(F).

pq = [(0,1),(-1,1),(-1,2),(-1,3),(-1,6),(-1,8),(-1,12),(-1,16)]
pairs = [(i,j) for i in range(7) for j in range(7-i)]
types = sorted((l+2*d+s,l,d,s) for l in range(7) for d in range(4)
               for s in range(7) if l+2*d+s <= 6)

@cache
def proper_terms(u,v,p,q):
    J = [sum(p**k*q**(n-k) for k in range(n+1)) for n in range(7)]
    B = [1]
    for r in range(1,7):
        B.append(-sum(comb(r,h)*J[r-h]*B[h] for h in range(r)))
    P = {}
    out = []
    for r,l,d,s in types:
        # Without p, the lower interval is Boolean. With p, this
        # representative has l whole lines, d whole planes, s singleton planes.
        v_single = v**s
        value = J[6-r]*B[r]*u**l*comb(v,2)**d*v_single
        if r < 6:
            total = 0
            for i,j in product(range(l+1),range(d+1)):
                for h,z in product(range(d-j+1),range(s+1)):
                    k = i+2*j+h+z
                    m = comb(l,i)*comb(d,j)*comb(d-j,h)*v**h*comb(s,z)
                    total += m*u**i*comb(v,2)**j*J[r+1-k]*B[k]
                    if k < r:
                        total += m*J[r-k]*P[i,j,h+z]
            P[l,d,s] = -total
            value += J[5-r]*P[l,d,s]*v_single
        out.append((l,d,s,value))
    return out

@cache
def H(a,b,u,v,p,q):
    return sum(comb(a,l)*comb(b,d)*comb(b-d,s)*value
               for l,d,s,value in proper_terms(u,v,p,q)
               if l<=a and d+s<=b)

g = (189,12962,59342,17442)
for p,q in pq:
    assert H(1,3,2,3,p,q) == sum(g[k]*(p*q)**k*(p+q)**(6-2*k)
                                    for k in range(4))

# Newton coefficients obtained by ordinary mixed forward differences of
# sampled values, independently of the flag calculation and basis translation.
diff = {(i,j): [(l,m,(-1)**(i+j-l-m)*comb(i,l)*comb(j,m))
                for l in range(i+1) for m in range(j+1)] for i,j in pairs}

for a0,b0 in [(1,3),(3,2),(5,1)]:
    print("base",a0,b0,"node, sign at base, # good/zero/bad coefficients,"
          " min nonzero signed coefficient, signed constant")
    for p,q in pq:
        tab = {(i,j,s,t):H(a0+i,b0+j,2+s,3+t,p,q)
               for i,j in pairs for s,t in pairs}
        ab = {(i,j,s,t):sum(w*tab[l,m,s,t] for l,m,w in diff[i,j])
              for i,j in pairs for s,t in pairs}
        sign = 1 if tab[0,0,0,0]>0 else -1
        vals = [sign*sum(w*ab[i,j,l,m] for l,m,w in diff[s,t])
                for i,j in pairs for s,t in pairs]
        print((p,q),sign,(sum(c>0 for c in vals),vals.count(0),sum(c<0 for c in vals)),
              min(c for c in vals if c),sign*tab[0,0,0,0])
```
