```python
from itertools import accumulate
from math import isqrt
from operator import sub

def gaussian_half(m, T):
    w = 5*m
    g = [1]
    for r in range(1, m+1):
        # The previous partial product is [w+r-1 choose r-1]_q.
        old_degree = w*(r-1)
        h = min(T, w*r//2)
        stop = min(h, old_degree)
        if stop >= len(g):
            g.extend(reversed(g[old_degree-stop : old_degree-len(g)+1]))
        g.extend([0]*(h+1-len(g)))
        lag = w+r
        if lag <= h:
            g[lag:] = map(sub, g[lag:], g[:-lag])
        for i in range(r):
            g[i::r] = accumulate(g[i::r])
    return g

def shift_sums(v, m, T, R, offsets):
    prefix = list(accumulate(v, initial=0))
    def grouped(k):
        total = 0
        for ell in range(2*k//(2*m-1)+1):
            lo = max(0, k-m*ell+(ell+2)//3)
            hi = k-m*ell+ell//2
            if lo <= hi:
                total += prefix[hi+1]-prefix[lo]
        return total
    checks = [grouped(T-d) for d in offsets]
    del prefix
    for step in (2*m-1, 3*m-1):
        for i in range(step):
            v[i::step] = accumulate(v[i::step])
    assert checks == [v[T-d] for d in offsets]
    return v[T-R:T+1][::-1]  # indexed by distance below T

def test(n):
    m = 5*n
    T = (5*m*m-5*m+4)//2
    var_num = 5*m*m*(6*m+1)
    offsets = [isqrt(j*j*var_num//192) for j in range(5)]
    R = offsets[-1]
    g = gaussian_half(m, T)
    for t in range(T, 1, -1):
        g[t] = g[t]-2*g[t-1]+g[t-2]
    g[1] -= 2*g[0]
    central_C = g[T]
    neg = [-c if c < 0 else 0 for c in g]
    for t,c in enumerate(g):
        if c < 0:
            g[t] = 0
    A = shift_sums(g, m, T, R, offsets)
    del g
    B = shift_sums(neg, m, T, R, offsets)
    del neg
    for d,(av,bv) in enumerate(zip(A,B)):
        if bv > av:
            print("COUNTEREXAMPLE n,k,A,B,coefficient:",
                  n,T-d,av,bv,av-bv,flush=True)
            return True
    assert min(A) > 0
    worst = 0
    for d in range(1,R+1):
        if B[d]*A[worst] > B[worst]*A[d]:
            worst = d
    net = A[0]-B[0]
    print(dict(n=n, T=T, tested_degrees=R+1, central_C_sign=(central_C>0)-(central_C<0),
               zero_coefficients=sum(av==bv for av,bv in zip(A,B)),
               worst_offset=worst, max_loss_ppm_floor=10**6*B[worst]//A[worst],
               quarter_sigma_loss_ppm_floors=[10**6*B[d]//A[d] for d in offsets],
               central_net_times_m4_times_exp_inverse_ppb_floor=
                   10**9*net*m**4*5**(5*m)//6**(6*m)), flush=True)
    if n in (1,61):
        print("Exact center n,k,C,A,B,A-B:",n,T,central_C,A[0],B[0],net,flush=True)
    return False

for n in (1,5,20,61,62,70,80):
    if test(n):
        break
```
