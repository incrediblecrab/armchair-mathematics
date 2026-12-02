```python
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from collections import Counter
import sympy as sp

d,k = 11,17
c = [0,1,1,2,2,3,14,15,15,16,16,17]
b = [k-i for i in c]
t = sp.symbols("t")

def scheme(name,c,b):
    s = len(c)-1
    k = b[0]
    a = [k-x-y for x,y in zip(c,b)]
    K = [1]
    I = sp.eye(s+1)
    A = sp.diag(*a)
    for i in range(s):
        A[i,i+1],A[i+1,i] = b[i],c[i+1]
        z,r = divmod(K[-1]*b[i],c[i+1])
        assert r == 0
        K.append(z)
    n = sum(K)
    V = [I,A]
    for i in range(1,s):
        V.append((A*V[-1]-a[i]*V[-1]-b[i-1]*V[-2])/c[i+1])
    bad = [(i,j,h,V[i][h,j]) for i in range(s+1)
           for j in range(i,s+1) for h in range(s+1)
           if V[i][h,j].q != 1 or V[i][h,j]<0]
    assert all(V[i][h,j]==V[j][h,i] for i in range(s+1)
               for j in range(s+1) for h in range(s+1))
    print("\n",name,"c,b,a:",c,b,a,"layers:",K)
    print("bad intersection numbers (i,j,h,p_ij^h):",len(bad),bad[:20])

    E = sorted(A.eigenvals(),reverse=True)
    assert len(E)==s+1 and all(e.is_Integer for e in E)
    E = list(map(int,E))
    U,M = [],[]
    for e in E:
        v = [Q(1),Q(e,k)]
        for i in range(1,s):
            v.append(((e-a[i])*v[-1]-c[i]*v[-2])/b[i])
        assert c[s]*v[-2]+a[s]*v[-1]==e*v[-1]
        U.append(v)
        M.append(n/sum(h*x*x for h,x in zip(K,v)))
    print("spectrum:",list(zip(E,map(str,M))))
    krein = {}
    for i,j,h in combinations_with_replacement(range(s+1),3):
        z = sum(K[r]*U[i][r]*U[j][r]*U[h][r] for r in range(s+1))
        krein[i,j,h] = z
    print("exact signs of unordered Krein triples:",
          dict(Counter((z>0)-(z<0) for z in krein.values())))
    print("negative Krein witnesses:",
          [(i,j,h,str(z*M[i]*M[j]/n)) for (i,j,h),z in krein.items() if z<0][:10])
    # Absolute bound for the span of entrywise products of two eigenspaces.
    violations = []
    for i,j in combinations_with_replacement(range(s+1),2):
        rank = sum(M[h] for h in range(s+1) if krein[tuple(sorted((i,j,h)))]!=0)
        bound = M[i]*M[j] if i!=j else M[i]*(M[i]+1)/2
        if rank>bound:
            violations.append((i,j,rank,bound))
    print("absolute bound violations:",violations)
    if name=="double":
        scores = [Q(i*i)*(1-U[1][1])/(1-U[1][i]) for i in range(s//2+1,s+1)]
        print("theta1 cosines:",list(map(str,U[1])),"scores for i=6..11:",list(map(str,scores)))
    return V,K,U,M

V,K,U,M = scheme("double",c,b)
m=d//2
Vq,Kq,Uq,Mq = scheme("antipodal quotient",c[:m+1],b[:m]+[0])
hc = [0]+[c[2*i]*c[2*i-1]//c[2] for i in range(1,m+1)]
hb = [b[2*i]*b[2*i+1]//c[2] for i in range(m)]+[0]
Vh,Kh,Uh,Mh = scheme("bipartite half",hc,hb)
```
