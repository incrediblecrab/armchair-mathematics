```python
from math import isqrt
from collections import Counter

def above(w, p, q):
    # Sign variations of leading principal minors of (p/q)I - A.
    prev, cur = 1, p
    sign, changes = 1, 0
    for i in range(len(w) + 1):
        if cur:
            s = 1 if cur > 0 else -1
            changes += s != sign
            sign = s
        if i < len(w):
            prev, cur = cur, p*cur - w[i]*q*q*prev
    return changes

Q = 1 << 100
def root(w, rank):
    lo, hi = 0, (2 + 2*isqrt(max(w)) + 2)*Q
    while hi-lo > 1:
        m = (lo+hi)//2
        if above(w, m, Q) >= rank:
            lo = m
        else:
            hi = m
    return lo, hi

def comet(n, h):
    return [1]*(n-1) if h == 0 else [h] + [1]*(n-2*h-1) + [h]

def folded(k, a, b):
    end = [k] if k else []
    return end + [1]*a + [2] + [1]*(b+1) + end

def gap(w):
    x, y = root(w, 1), root(w, 2)
    return x[0]-y[1], x[1]-y[0]

def show72(I):
    d = Q >> 72
    return I[0]//d, -(-I[1]//d)

n, k, a, b = 35, 6, 4, 5
w = folded(k, a, b)
A = gap(w)
C = [(gap(comet(n,h)),h) for h in range((n-2)//2+1)]
B,h = min(C)
assert all(B[1] < v[0] for v,j in C if j != h)
print("seed: 2^72 boxes r_a, lambda2, r_b, lambda1:",
      [show72(root(v,i)) for v,i in
       [([k]+[1]*a,1),(w,2),([k]+[1]*b,1),(w,1)]])
print("seed: winning comet h, tree and comet gaps *2^72, ratio *10^6:",
      h,show72(A),show72(B),
      (10**6*A[0]//B[1], -(-10**6*A[1]//B[0])))

M = {n:max((h-1)**(n-2*h-2) for h in range(3,(n-2)//2+1))
     for n in range(8,200)}
counts, below, weakest = Counter(), Counter(), {}
for k in range(64):
    for a in range(1,65):
        for b in range(a+1, 199-3*k-2*a-4+1):
            n = 3*k+2*a+b+4
            group = (k>=4, n>=21)
            counts[group] += 1
            # Lower bound on (g/G_n)^2. For k>=3 use two short
            # brooms and the half-line vector; for k<=2 use Y(2,2,3).
            num, den = M[n], (196*(k-1)**(2*a+1) if k>=3 else 2500)
            for threshold in (1,10,50,100):
                if num <= threshold**2*den:
                    below[group,threshold] += 1
            if group not in weakest or num*weakest[group][1] < den*weakest[group][0]:
                weakest[group] = (num,den,(k,a,b,n))
for group in sorted(counts):
    num,den,arg = weakest[group]
    print("(k>=4,n>=21)",group,"count",counts[group],
          "not screened at ratios 1,10,50,100:",
          [below[group,t] for t in (1,10,50,100)],
          "weakest bound floor(1000*ratio_bound), triple/order:",
          isqrt(10**6*num//den),arg)
```
