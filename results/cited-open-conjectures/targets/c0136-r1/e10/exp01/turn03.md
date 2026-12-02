```python
from math import comb, factorial, lcm
from collections import Counter
import numpy as np

def v(x):
    if x == 0:
        return 10000
    t = 0
    while x % 5 == 0:
        t += 1
        x //= 5
    return t

G, N, Z = 50, 30, -10000
V = [g//2 + v(factorial(g//2)) for g in range(G+1)]
# H[k,n,m,g]: denominator-exponent bound on [x_1^2 ... x_m^2]
# (sum x)^k F_{g,n}, as a polynomial in the n-m free variables.
H = np.full((5,N+1,N+1,G+1), Z, dtype=np.int32)
gen = np.arange(G+1)
diff = gen[:,None] - gen[None,:]
idx = diff.clip(min=0)
for n in range(1,N+1):
    for m in range(n+1):
        for k in range(5):
            e = n-3+k
            if e >= 2*m and (m<n or e==2*m):
                H[k,n,m,0] = v(factorial(e-2*m))-v(factorial(e))
            elif e < 0 and m==0:
                H[k,n,m,0] = 0  # unstable rational function; only k>=2 used in splits
    if n==1:
        for g in range(1,G+1):
            for k in range(5):
                H[k,1,0,g] = v(factorial(g))
                if 3*g-2+k==2:
                    H[k,1,1,g] = H[k,1,0,g]
        continue
    splits = np.full((n,G+1), Z, dtype=np.int32)
    if n>=3:
        for m in range(n):
            # For given free labels in the first component and i1 constrained
            # labels there, the binom(m,i1) projected terms are identical.
            best = np.full(diff.shape, Z, dtype=np.int32)
            for i in range(1,n//2+1):
                for i1 in range(max(0,m-(n-i)), min(i,m)+1):
                    x = H[2,i,i1,:][None,:] + H[2,n-i,m-i1,:][idx] - v(comb(m,i1))
                    np.maximum(best,x,out=best)
            splits[m] = np.where(diff>=0,best,Z).max(axis=1)
    for g in range(1,G+1):
        if n==2:
            L = lcm(*(2*j+1 for j in range(g+1)))
            e = 3*g-1
            c = [sum((-3)**j * comb(g,j) * (L//(2*j+1)) * comb(e-2*j,a-j)
                     for j in range(min(g,a,e-a)+1)) for a in range(e+1)]
            cost = v(L*factorial(g))
            H[0,2,0,g] = cost-min(map(v,c))
            H[0,2,1,g] = cost-v(c[2])
        for m in range(n+1):
            if n>=3 and m<n and 3*g-3+n>=2*m:
                # Project the n-point KdV equation. On the left this gives
                # (sum of free x) F_projected plus m dilaton terms.
                t = v(2*g+n-1) + max(H[4,n,m,g-1],splits[m,g])
                if m:
                    t = max(t, H[0,n-1,m-1,g] - v(m*(2*g+n-3)))
                    t = min(t, H[0,n,m-1,g])
                H[0,n,m,g] = min(t,V[g])
            if m==n and 3*g-3+n==2*m:
                H[0,n,m,g] = H[0,n,m-1,g]
            for k in range(1,5):
                t = H[k-1,n,m,g] if m<n else Z
                if m:
                    # String applied to the extra zero hits a constrained
                    # tau_2, then dilaton removes the resulting tau_1.
                    t = max(t, H[k-1,n-1,m-1,g] - v(m*(2*g+n+k-4)))
                H[k,n,m,g] = t

def parts(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for rest in parts(n-i,i):
            yield (i,)+rest

stats, remain, shapes = Counter(), Counter(), Counter()
for r in range(4,31):
    for lam in parts(r):
        m = lam.count(1)
        if len(lam)-m<2:
            continue
        n = len(lam)+2
        count = (149-r)//2-max(5,lam[-1]+1)+1
        bound = int(H[0,n,m,50])
        stats[bound] += count
        if bound>25:
            remain[(r,bound)] += count
            shapes[(n,m)] += 1
assert sum(stats.values())==1470732
print("projected KdV upper bound -> profile count:", sorted(stats.items()))
print("not yet certified:",sum(remain.values()),"profiles;",sum(shapes.values()),"small partitions")
print("remaining (n,m) -> small partitions:",sorted(shapes.items()))
print("remaining (r,bound) -> profiles:",sorted(remain.items()))
```
