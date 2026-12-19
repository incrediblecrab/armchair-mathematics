```python
from functools import cache
from math import comb
from fractions import Fraction

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def kernel(N, d):
    D, E, F, W = 2*N, 2*N, 2*N, 4*N
    K = D + E - d
    cv = [sum(C(F,j)*C(E,v-j)*C(K+j,2*N)
              for j in range(max(0,v-E), min(F,v)+1))
          for v in range(min(W,d)+1)]
    return [(d-v, v, C(D,d-v)*c) for v,c in enumerate(cv)
            if c and 0 <= d-v <= D]

def collapsed(N, H, ker):
    P, A, W = 5*N, 2*N, 4*N
    # t counts selected labels in the pool of P, including all u forced ones.
    # After selecting t labels, summing over u gives
    # sum_u C(d-v,u) C(t,u) = C(d-v+t,t).
    gamma = [sum(w*C(m+t,m)*C(W-v,H-t) for m,v,w in ker)
             for t in range(min(P,H)+1)]
    base = [C(P,t)*g for t,g in enumerate(gamma)]
    # i counts selected ineligible labels. All H-i others can be marked.
    by_i = [C(P-A,i)*sum(C(A,t-i)*gamma[t]
                          for t in range(i,min(i+A,len(gamma)-1)+1))
            for i in range(min(P-A,H)+1)]
    row = [sum(c*C(H-i,q) for i,c in enumerate(by_i[:H-q+1]))
           for q in range(H+1)]
    return base, by_i, row

def ulc(a, H):
    # Log-concavity after dividing coefficient t by C(H,t).
    nz = [i for i,x in enumerate(a) if x]
    if not nz:
        return True
    return (len(nz) == nz[-1]-nz[0]+1 and
            all(a[t]**2*t*(H-t) >=
                a[t-1]*a[t+1]*(t+1)*(H-t+1)
                for t in range(nz[0]+1,nz[-1])))

stats = [0,0,0]
best = None
for N in range(1,9):
    for d in range(6*N+1):
        ker = kernel(N,d)
        for H in range(2,9*N+1):
            base, by_i, a = collapsed(N,H,ker)
            assert all(ulc(g,H) for g in (base,by_i,a)), (N,d,H)
            assert sum(base) == sum(by_i) == a[0]
            stats[0] += 1
            stats[1] += bool(a[0])
            for q in range(1,H):
                L,M,R = a[q-1:q+2]
                if not L*R:
                    continue
                stats[2] += 1
                if best is None or M*M*best[1] < L*R*best[0]:
                    best = (M*M,L*R,N,d,H,q)
    print("exhausted N =", N, flush=True)

a = collapsed(2,5,kernel(2,3))[2]
assert [C(4,2)*x for x in a] == [
    436395960,1309187880,1496214720,805654080,201413520,18310320]
print("rows, nonzero rows, positive-endpoint triples:", stats)
print("minimum (N,d,H,q), ratio:", best[2:], Fraction(best[0],best[1]))

# Multiply the proposed F by d! H!, an irrelevant common factor.
d, H = 3, 5
lim = [sum(C(d,u)*C(H,u)*2**u*8**(d-u) *
           sum(C(u,i)*5**(u-i)*2**i *
               C(H-u,q-i)*9**(H-u-q+i)*6**(q-i)
               for i in range(max(0,q-H+u),min(q,u)+1))
           for u in range(min(d,H)+1)) for q in range(H+1)]
q = 2
rinf = Fraction(lim[q]**2,lim[q-1]*lim[q+1])
print("fixed (d,H,q)=(3,5,2), exact limiting ratio:", rinf)
for N in (2,8,32,128,512,2048):
    a = collapsed(N,H,kernel(N,d))[2]
    r = Fraction(a[q]**2,a[q-1]*a[q+1])
    err = max(abs(Fraction(x*lim[0],a[0]*y)-1) for x,y in zip(a,lim))
    print("N, floor(10^8 ratio), floor(10^8 max relative profile error):",
          N, (10**8*r)//1, (10**8*err)//1, flush=True)
```
