```python
from fractions import Fraction as Q
from math import comb, factorial

# Compress the infinite-family certificate. For n > 52 and k <= n/2,
# the larger side b has size >= 27. Only use profiles with f+2t <= d.
# L[m][p] is the S_m probability of parity p and no 1- or 2-cycles.
L = [(Q(1), Q(0)), (Q(0), Q(0)), (Q(0), Q(0))]
for m in range(3, 28):
    L.append(tuple(((m-1)*L[m-1][1-p] + L[m-3][p])/m for p in (0,1)))
h = [sum(row) for row in L]
assert min(h[3:6]) == Q(1,5)  # recurrence then gives h[m] >= 1/5 for m >= 3

def certificates(d, cap, c):
    prof = [(f,t,f+2*t,comb(f,2)+t,factorial(f)*2**t*factorial(t))
            for t in range(d//2+1) for f in range(d-2*t+1)]
    # For each small-side profile, sum its guaranteed contribution over
    # large-side profiles: each required sign has probability >= c/z.
    weights = [Q(0)]*(d+1)
    for f,t,i,u,z in prof:
        for g,v,j,w,zz in prof:
            y = min(cap, f*g+u*w)
            weights[i] += 2*c*Q(y,(1+y)*z*zz)
    exact = [sum(weights[i]*h[k-i] for i in range(min(k,d)+1))
             for k in range(2,d+3)]
    generic = sum(weights)*Q(1,5)  # k >= d+3
    return weights, exact+[generic]

bound = Q(89,325)
for c in (Q(1,10), Q(1,9)):
    M = next(m for m in range(3,23) if min(min(row) for row in L[m:m+3]) >= c)
    # Three consecutive base rows suffice by convexity of the recurrence.
    print("per-sign constant",c,"M",M,"base rows",L[M:M+3])
    for d in range(4,11):
        assert 27-d >= M
        for cap in (2,3,4,5,6):
            w, vals = certificates(d,cap,c)
            if min(vals) > bound:
                print("d",d,"cap",cap,"weights by i",list(map(str,w)))
                print("floor(325*lower) for k=2 through",d+2,
                      "then all k >=",d+3,":",[int(325*x) for x in vals])
                print("minimum",min(vals),"generic",vals[-1])
                break
        else:
            continue
        break
```
