```python
from math import comb
from functools import cache

# Evaluate q^6 H*(p/q) directly from the kernel, independently of Theorem 4.9.
# With Z=zeta^sgn, V=(zeta^rev)^sgn, the dual kernel is V^{-1} Z.
# Thus H*=K^{-1} V, K=(Z-xV)/(1-x), K_FG=(-1)^d(1+x+...+x^d).
pairs = [(i,j) for i in range(7) for j in range(7-i)]
types = sorted((i+2*j+h,i,j,h) for i in range(7) for j in range(4)
               for h in range(7) if i+2*j+h <= 6)
delta = {(i,j): [(l,m,(-1)**(i+j-l-m)*comb(i,l)*comb(j,m))
                 for l in range(i+1) for m in range(j+1)] for i,j in pairs}

@cache
def terms(u,v,p,q):
    J = [sum(p**k*q**(d-k) for k in range(d+1)) for d in range(7)]
    # U(F)=(-1)^rank(F) q^rank(F) K^{-1}_{0F}(p/q).
    B = [1]
    for r in range(1,7):
        B.append(-sum(comb(r,k)*J[r-k]*B[k] for k in range(r)))
    P, out = {}, []
    for r,i,j,h in types:
        # Without p: i singleton lines, j doubleton planes, h singleton planes.
        value = B[r]*J[6-r]*u**i*comb(v,2)**j
        if r < 6:
            # With p: i full lines, j full planes, h singleton planes.
            total = 0
            for l in range(i+1):
                for m in range(j+1):
                    for n in range(j-m+1):
                        for z in range(h+1):
                            k = l+2*m+n+z
                            w = comb(i,l)*comb(j,m)*comb(j-m,n)*v**n*comb(h,z)
                            total += w*u**l*comb(v,2)**m*J[r+1-k]*B[k]
                            if k < r:
                                total += w*J[r-k]*P[l,m,n+z]
            P[i,j,h] = -total
            value += J[5-r]*P[i,j,h]
        out.append((i,j,h,v**h*value))
    return out

def H(a,b,u,v,p,q):
    # Eliminating U(top) gives q^6 H*(p/q)=sum_{F<top} J[6-rank(F)] U(F).
    return sum(comb(a,i)*comb(b,j)*comb(b-j,h)*value
               for i,j,h,value in terms(u,v,p,q) if i<=a and j+h<=b)

g = (189,12962,59342,17442)
for p,q in [(-1,1),(-2,5),(-1,18),(0,1),(1,1),(2,1),(3,1)]:
    assert H(1,3,2,3,p,q) == sum(c*(p*q)**k*(p+q)**(6-2*k)
                                    for k,c in enumerate(g))

# Compute every coefficient in the product Newton basis on each orthant.
# Both degree bounds (total degree <=6 in each parameter pair) follow by
# counting active pages and individually chosen points before pages fill.
for a0,b0 in [(1,3),(3,2),(5,1)]:
    for p,q,sgn in [(-1,1,-1),(-2,5,1),(-1,18,-1),(0,1,1)]:
        tab = {(i,j,s,t):H(a0+i,b0+j,2+s,3+t,p,q)
               for i,j in pairs for s,t in pairs}
        ab = {(i,j,s,t):sum(w*tab[l,m,s,t] for l,m,w in delta[i,j])
              for i,j in pairs for s,t in pairs}
        vals = [sgn*sum(w*ab[i,j,l,m] for l,m,w in delta[s,t])
                for i,j in pairs for s,t in pairs]
        nonzero = [x for x in vals if x]
        print("base", (a0,b0), "x", (p,q), "sign", sgn,
              "nonzero", len(nonzero), "min signed nonzero", min(nonzero),
              "signed constant", vals[0])
```
