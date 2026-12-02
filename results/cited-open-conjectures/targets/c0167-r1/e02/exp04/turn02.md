```python
from math import isqrt, comb
from functools import cache

W = 10**12

@cache
def w(d):
    return isqrt(W*W // d)

def randic(k, s, t, r):
    h = k-1
    D, E = h+t, h+s
    edges = ((comb(s,2), D*D), (s*(k-s), D*h), (comb(k-s,2), h*h),
             (comb(t,2), E*E), (t*(k-t), E*h), (comb(k-t,2), h*h),
             (s*t-r, D*E), (r, 2*D), (r, 2*E))
    L = sum(n*w(d) for n,d in edges)
    return L, L + sum(n for n,d in edges)

def quotient(k, s, t, r):
    a,b,c,d = s-1,k-s,t-r,k-t
    return ((0,a,b,0,c,0,r), (1,a-1,b,r,c,0,0), (1,a,b-1,0,0,0,0),
            (0,a,0,r-1,c,d,1), (1,a,0,r,c-1,d,0), (0,0,0,r,c,d-1,0),
            (1,0,0,1,0,0,0))

def above(Q, u):
    # Odd u makes u/W nonintegral: no integer leading principal
    # submatrix of Q can have this rational number as an eigenvalue.
    assert u % 2
    A = [[(u if i == j else 0)-W*v for j,v in enumerate(row)]
         for i,row in enumerate(Q)]
    prev, neg = 1, 0
    for i in range(7):
        H = A[i]
        p = H[i]
        assert p
        neg += (p < 0) != (prev < 0)
        for B in A[i+1:]:
            z = B[i]
            for j in range(i+1,7):
                B[j] = (p*B[j]-z*H[j]) // prev
        prev = p
    return neg

def gap_bounds(k, Q, RL, RH):
    # Bisect on odd numerators. The endpoints start below 0 and above
    # maximum degree. Two untouched vertices per clique induce 2K2.
    a,b = -1,k*W
    while b-a > 1:
        m = (a+b)//2
        if above(Q, 2*m+1) >= 2:
            a = m
        else:
            b = m
    return RL-W-(2*b+1), RH-W-(2*a+1)

def schur_cert(k, s, t, r, u):
    # At z=u/W>0, eliminating Z adds BB^T/z, of norm (r+1)/z.
    # lambda_2(C)+1 <= sqrt(k^2-st+r). Clear denominators exactly.
    v = u*(u+W)-(r+1)*W*W
    return u > 0 and v > 0 and v*v >= (k*k-s*t+r)*(W*u)**2

total = schur = direct = 0
finalists = []
print("All gap interval endpoints are integers over", W, flush=True)
for k in range(4,25):
    seed = (k,2,2,1)
    g,h = gap_bounds(k, quotient(*seed), *randic(*seed))
    contenders = [(g,h,seed)]
    for s in range(2,k-1):
        for t in range(2,k-1):
            for r in range(1,t):
                total += 1
                p = (k,s,t,r)
                if p == seed:
                    continue
                L,H = randic(*p)
                # Largest odd u strictly below L-W-h. If at most one
                # eigenvalue exceeds u/W, this gap exceeds the seed's.
                u = 2*((L-W-h-2)//2)+1
                if schur_cert(*p,u):
                    schur += 1
                    continue
                Q = quotient(*p)
                direct += 1
                if above(Q,u) >= 2:
                    a,b = gap_bounds(k,Q,L,H)
                    contenders.append((a,b,p))
    upper = min(b for a,b,p in contenders)
    winners = [v for v in contenders if v[0] <= upper]
    finalists.extend(winners)
    print("k, possible minimizers (gap_lo,gap_hi,parameters):",
          k, winners, flush=True)

upper = min(b for a,b,p in finalists)
print("cases, Schur eliminations, direct comparisons:", total, schur, direct)
print("global minimum candidates:", [v for v in finalists if v[0] <= upper])
print("all cases strictly positive:", min(a for a,b,p in finalists) > 0)
```
