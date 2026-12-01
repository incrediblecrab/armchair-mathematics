```python
from math import comb
from functools import lru_cache
def run(q):
    @lru_cache(None)
    def Q(n,k):
        if not 0<=k<=n:return 0
        if k==0 or k==n:return 1
        return Q(n-1,k-1)+q**k*Q(n-1,k)
    @lru_cache(None)
    def f(d,n,S):
        if not S:return 1
        k=S[-1]
        return sum(Q(d,a)*comb(n,k-a)*f(a,k-a,S[:-1]) for a in range(max(0,k-n),min(d,k)+1))
    m=q**4
    b=q**16
    alpha=[]
    for mask in range(16):
        S=tuple(j+1 for j in range(4) if mask>>j&1)
        alpha.append(f(8,m,S)+(b*(f(4,1,S[:-1])-f(4,1,S)) if 4 in S else 0))
    h=alpha[:]
    for j in range(4):
        for i in range(16):
            if i>>j&1:h[i]-=h[i^1<<j]
    A=h[15];B=h[14]+h[13]+h[11];C=h[10]
    disc=B*B-4*A*C
    print(q, 'disc sign', (disc>0)-(disc<0), 'ratios',B/A,C/A)
    if disc<0:
        print('gamma',A,B,C,'H',A,4*A+B,6*A+2*B+C,'disc',disc)
        return True
for q in (2,3,4,5,7,8,11,13,16,19,23,27,32,49,81,101,251,512,1009,10007):
    if run(q):break
```
