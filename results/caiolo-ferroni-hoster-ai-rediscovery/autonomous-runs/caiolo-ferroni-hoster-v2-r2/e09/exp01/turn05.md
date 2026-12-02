```python
from collections import Counter
import sympy as S

# Independent labeled-flat inversion for both spanning base types in AG(2,2).
# The bit p of a subspace mask indicates that the ambient vector p belongs.
def binary_check(B):
    cols = [1 | (i<<1) | (j<<2) | (u<<3) | (v<<4)
            for i,j in B for u in range(2) for v in range(2)]
    todo, seen = [1], {1}
    while todo:
        W = todo.pop()
        for p in cols:
            if W & (1<<p):
                continue
            U = W | sum(1<<(w^p) for w in range(32) if W & (1<<w))
            if U not in seen:
                seen.add(U)
                todo.append(U)
    flats = sorted((W.bit_count().bit_length()-1,
                    sum(1<<j for j,p in enumerate(cols) if W & (1<<p)))
                   for W in seen)
    rank, mask = zip(*flats)
    lower = [[j for j in range(i) if mask[j]&~m == 0] for i,m in enumerate(mask)]
    at = (0,-1,2)
    H = [[int(i==0)]*3 for i in range(len(flats))]
    for s in range(len(flats)):
        mu = {s:1}
        for t in range(s+1,len(flats)):
            if mask[s]&~mask[t]:
                continue
            mids = [w for w in lower[t] if w in mu]
            mu[t] = -sum(mu[w] for w in mids)
            for i,x in enumerate(at):
                K = (-1)**(rank[t]-rank[s])*sum(mu[w]*x**(rank[w]-rank[s])
                                                  for w in mids+[t])
                barK, rem = divmod(K,x-1)
                assert not rem
                H[t][i] += H[s][i]*barK
    a,c,H2 = H[-1]
    b,rem = divmod(H2-81*a-4*c,18)
    assert not rem
    print("B",B,"rank counts",sorted(Counter(rank).items()),"H(0,-1,2)",H[-1],
          "gamma",(a,b,c),"disc",b*b-4*a*c)
binary_check([(0,0),(1,0),(0,1)])
binary_check([(0,0),(1,0),(0,1),(1,1)])

q,x,m,n,L,I = S.symbols("q x m n L I")
# Compact coefficient representation in terms of the base's flag h-numbers.
Y=1-n-L+I
a=(q**4-1)*(q**3-1)*Y
b=((q**2+q+1)*(q**4+q**3+q-2)*Y
   +q**3*(q**4+q**3+q**2-q-1)*(n-1)
   +(q**7+q**5-q**2-q+1)*(L-1))
c=(q**5*(q+1)*L+q**3*(q+1)*(n-1)
   +(q*(q+1)-1)*(L-1)+q*(q+1)*Y)
R=S.Poly(q*b-2*a-q*q*c,n,L,I)
k,u,v,w=[R.coeff_monomial(i) for i in (1,n,L,I)]
h=v+2*w
cert=[-v,-h,2*k+6*u+6*h,2*k+(q+2)*(2*u+(q+1)*h),2*u+(q+1)*h]
for f in cert:
    cs=S.Poly(f.subs(q,x+3),x).all_coeffs()
    print("shifted certificate (degree,min coeff,constant)",len(cs)-1,min(cs),cs[-1])
    assert min(cs)>0

# Independent symbolic slab calculation: m base points of rank two,
# now with THREE vertical dimensions, rather than a planar base and two.
C=[(-1)**i*sum(x**j for j in range(i+1)) for i in range(6)]
D={}
for k0 in (1,2):
    for d in range(4):
        r=k0+d
        z=C[r]
        terms=[]
        for j in range(1,k0+1):
            for e in range(d+1):
                if (j,e)==(k0,d):
                    continue
                gauss=1 if e in (0,d) else sum(q**i for i in range(d))
                f=(m if j<k0 else 1)*gauss*q**(j*(d-e))*D[j,e]
                z+=f*C[r-j-e]
                terms.append(f*(-x)**(r-j-e))
        D[k0,d]=-S.expand(z)
H=S.expand((-x)**5+D[2,3]+sum(terms))
slab={n:m*q,L:q*q+m,I:m*q*(q+1)}
diff=S.expand(H-(a*(1+x)**4+b*x*(1+x)**2+c*x**2).subs(slab))
print("one-dimensional-base slab inversion minus two-dimensional-base formula:",diff)
assert diff==0
```
