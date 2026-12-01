```python
from math import comb
from functools import lru_cache
from itertools import combinations
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    if not 0<=k<=n:return 0
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def candidate(q,k):
    d=2*(k-1);m=q**(k-1);blocks=q**((k-1)**2)
    @lru_cache(None)
    def f(d,n,S):
        if not S:return 1
        s=S[-1]
        return sum(gb(d,a,q)*comb(n,s-a)*f(a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
    R=tuple(range(1,k))
    subs=lambda R: (S for j in range(len(R)+1) for S in combinations(R,j))
    A={S:f(d,m,S)+(blocks*(f(k-1,1,S[:-1])-f(k-1,1,S)) if k-1 in S else 0) for S in subs(R)}
    B={S:sum((-1)**(len(S)-len(T))*A[T] for T in subs(S)) for S in A}
    g=[0]*((k-1)//2+1)
    for S in subs(R[:-1]):
        if all(j-i>=2 for i,j in zip(S,S[1:])):
            g[len(S)]+=B[tuple(i for i in R if i not in S)]
    return g
for q in (2,3,5,7,11,17,31,64,101,256,1024,32768):
    g=candidate(q,5)
    print(q,g if q<12 else [v/g[0] for v in g],g[1]**2<4*g[0]*g[2])
```

