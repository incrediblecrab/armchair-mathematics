```python
from math import comb
from functools import lru_cache

def candidate(q):
    @lru_cache(None)
    def G(d,a):
        if not 0 <= a <= d: return 0
        if a == 0 or a == d: return 1
        return G(d-1,a-1)+q**a*G(d-1,a)
    @lru_cache(None)
    def A(d,n,S):
        if not S: return 1
        k=S[-1]
        return sum(G(d,k-b)*comb(n,b)*A(k-b,b,S[:-1])
                   for b in range(max(0,k-d),min(n,k)+1))
    m=q**4
    h=[(G(8,4)-q**16,4,0),(q**16,4,1),
       (m*G(8,3)-q**16*G(4,3),3,1)]
    h += [(G(8,4-b)*comb(m,b),4-b,b) for b in (2,3,4)]
    def alpha(T):
        if not T or T[-1]<4: return A(8,m,T)
        return sum(c*A(d,n,T[:-1]) for c,d,n in h)
    B=[alpha(tuple(i+1 for i in range(4) if j>>i&1)) for j in range(16)]
    for i in range(4):
        for j in range(16):
            if j>>i&1: B[j]-=B[j^(1<<i)]
    a,b,c=B[15],B[14]+B[13]+B[11],B[10]
    return (a,b,c),b*b-4*a*c

for q in (2,3,4,5,8,16,31,64,127,256,1024,4096,65537):
    g,D=candidate(q)
    print(q, "D sign", (D>0)-(D<0), "b^2/(ac)",g[1]**2/(g[0]*g[2]))
    if D<0:
        a,b,c=g
        print("gamma:",g,"quartic descending first three:",a,4*a+b,6*a+2*b+c,"D:",D)
        break
```
