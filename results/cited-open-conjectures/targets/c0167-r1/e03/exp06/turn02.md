```python
from math import comb, isqrt
from functools import lru_cache
from collections import Counter

# Independent exhaustive check of the finite remainder; keep enough
# precision to distinguish the minimizers, not merely the sign.
Q = 1 << 50

@lru_cache(None)
def W(i, j):
    return isqrt(Q*Q // (i*j))

@lru_cache(None)
def clique(k, pairs, triples):
    ns = (k-pairs-triples, pairs, triples)
    return sum((comb(ns[i], 2) if i == j else ns[i]*ns[j])
               * W(k+i-1, k+j-1)
               for i in range(3) for j in range(i, 3)
               if ns[i] and ns[j] and (i != j or ns[i] >= 2))

def edge_sum(a, b, c, h, u, v, z):
    r = (clique(a, h+u, z) + clique(b, h+v, z) + clique(c, u+v, z)
         + h*W(a,b) + u*W(a,c) + v*W(b,c)
         + z*(W(a+1,b+1) + W(a+1,c+1) + W(b+1,c+1)))
    m = comb(a,2) + comb(b,2) + comb(c,2) + h+u+v+3*z
    return r, m  # r <= Q*R < r+m

def two_above(args, p):
    # At t=p/Q>3, test n_+(K(t))>=2 using its real-rooted cubic.
    a,b,c,h,u,v,z = args
    x,y,w = p-Q,p-2*Q,p-3*Q
    assert w > 0
    base = x*y*w
    L,M,N = Q*Q*y*w, Q*Q*x*w, Q*Q*x*y
    def diag(k,j):
        return (k*Q-p)*base + (k-j-z)*L + j*M + z*N
    A,B,C = diag(a,h+u),diag(b,h+v),diag(c,u+v)
    H,U,V = h*M+z*N,u*M+z*N,v*M+z*N
    poly = (1,-A-B-C,A*B+A*C+B*C-H*H-U*U-V*V,
            -A*B*C-2*H*U*V+A*V*V+B*U*U+C*H*H)
    signs = [j>0 for j in poly if j]
    return sum(i!=j for i,j in zip(signs,signs[1:])) >= 2

def gap_interval(args):
    r,m = edge_sum(*args)
    lo,hi = 3*Q+1,(args[0]+3)*Q
    assert two_above(args,lo) and not two_above(args,hi)
    while hi-lo>1:
        mid = (lo+hi)//2
        if two_above(args,mid):
            lo = mid
        else:
            hi = mid
    return r+Q-hi, r+m+Q-lo

ref = (31,31,1,1,0,1,0)
upper = gap_interval(ref)[1]
results = Counter()
close = []
for c in range(1,10):
    for d in range(10-c):
        for b in range(c,32):
            a,n = b+d,2*b+d+c
            if n<6:
                continue
            for z in range(c+1):
                for u in range(c-z+1):
                    for v in range(c-z-u+1):
                        for h in range(min(a-u-z,b-v-z)+1):
                            if not z and ((h>0)+(u>0)+(v>0)<2):
                                continue
                            args = a,b,c,h,u,v,z
                            r,m = edge_sum(*args)
                            s = r-upper
                            assert s>2*Q
                            if s*s >= (comb(n,2)-m)*Q*Q:
                                results["complement"] += 1
                            elif s >= (b+2)*Q:
                                results["clique perturbation"] += 1
                            elif b>c+1 and (s-b*Q)*(b-c-1)>=2*Q:
                                results["projected bound"] += 1
                            elif not two_above(args,s+Q):
                                results["Schur inertia"] += 1
                            else:
                                results["near minimum"] += 1
                                close.append((gap_interval(args),args))
print("Exhaustive tuples:",sum(results.values()),dict(results))
print("Smallest rigorous gap intervals, endpoints divided by",Q)
for interval,args in sorted(close)[:10]:
    print(interval,args)
```
