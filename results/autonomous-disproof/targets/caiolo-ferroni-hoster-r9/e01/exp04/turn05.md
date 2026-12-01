```python
from math import comb, prod

def upper_signs(sizes, q):
    # q counts declared singleton classes. Holding q fixed gives a
    # multi-affine polynomial, evaluable formally even at sizes all 1.
    e = [1] + [0]*7
    for m in sizes:
        for i in range(7, 0, -1):
            e[i] += m*e[i-1]
    h = []
    for mask in range(64):
        R = [r for r in range(1,7) if mask >> (r-1) & 1]
        f = 0
        for p in range(len(R)+1):
            T, U = R[:p], [r-1 for r in R[p:]]
            k = T[-1] if T else 0
            nested = prod(comb(j,i) for i,j in zip(T,T[1:]))
            if not U:
                f += nested*e[k]
            elif U[0] >= max(1,k):
                u = U[0]
                f += (nested*(e[k]*comb(7-k,u-k)-comb(q,u)*comb(u,k))
                      * prod(comb(7-i,j-i) for i,j in zip(U,U[1:])))
        h.append(f)
    for i in range(6):
        for mask in range(64):
            if mask & (1<<i):
                h[mask] -= h[mask^(1<<i)]
    g = [0]*4
    for S in range(32):
        if not (S & (S<<1)):
            g[S.bit_count()] += h[63^S]
    d,c,B,a = [7*v-e[6]*w for v,w in zip(g,(1,114,720,272))]
    return (a,d-c+B-a,a-8*B+64*c-512*d,d)

# The omitted all-singleton unions subtract constants depending on q,
# not on the other sizes. Hence all positive-degree coefficients of
# the expansion in e_j(size_i-1) can be computed once at formal q=0.
V = [upper_signs([2]*j+[1]*(7-j),0) for j in range(8)]
coeff = []
while V:
    coeff.append(V[0])
    V = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(V,V[1:])]
print("7 times sign forms at b=e6/7, by degree in sizes-1:")
for j,row in enumerate(coeff):
    print(j,row)
print("constant row replacing degree zero, by singleton count:")
for q in range(8):
    const = upper_signs([1]*7,q)
    z = [0]*q + list(range(1,8-q))
    e = [1]+[0]*7
    for m in z:
        for i in range(7,0,-1):
            e[i] += m*e[i-1]
    certified = tuple(const[k]+sum(e[j]*coeff[j][k] for j in range(1,8))
                      for k in range(4))
    assert certified == upper_signs([x+1 for x in z],q)
    print(q,const)
```
