```python
from math import comb

def C(n, j):
    return comb(n, j) if n >= j else 0

def ceildiv(x, y):
    return -(-x // y)

def data(N, a, b0, b1, c0, c1):
    k = N-1
    B = (N*k, N*N)
    T = (N*k*(N-2)//12, N*N*k//4)
    W = ((N//2-1)*c0 + (N//2)*c1, k*c1)
    # Blow up P^3 at the plane-flats, then along the pair-flats.
    # A pair center has normal bundle O(1-k)^2 and meets point
    # exceptional divisors of total height W[i].
    V = a**3 - sum(t*c**3 for t,c in zip(T,(c0,c1)))
    P = C(a-1,3) - sum(t*C(c,3) for t,c in zip(T,(c0,c1)))
    for n,b,w in zip(B,(b0,b1),W):
        V += n*(3*(w-a)*b*b - 2*(k-1)*b**3)
        P += n*((1-a+w)*C(b,2) - (k-1)*((b**3-b)//3))
    return V,P

def amin(N,b0,b1,c0,c1):
    k = N-1
    W0 = (N//2-1)*c0 + (N//2)*c1
    W1 = k*c1
    # The singleton LP is minimized at the smallest u, since even
    # where v=(c1-u)/2 the objective slope is N/2-1 > 0.
    U = max(3*b0,c0)  # 3u
    singleton = ceildiv(2*k*U + N*max(6*b1,3*c1-U),6)
    return max(N*b1,ceildiv(N*max(c0,c1),2),
               W0-(k-1)*b0,W1-(k-1)*b1,singleton)

def search(m,limit):
    N = 1 << (m-1)
    totals = [0,0,0]  # nef, big, negative signed Euler among big
    best = None
    by_b = []
    for b1 in range(1,limit+1):
        hi = (2*N-1)*b1-1
        cap = 2*hi//N
        local = None
        for b0 in range(b1):
            for c0 in range(3*b0,cap+1):
                for c1 in range(b0+2*b1,cap+1):
                    lo = amin(N,b0,b1,c0,c1)
                    if lo > hi:
                        continue
                    v,p = data(N,lo,b0,b1,c0,c1)
                    s2 = N*(N-1)*b0*b0 + N*N*b1*b1
                    sC = N*(N-1)*C(b0,2) + N*N*C(b1,2)
                    for a in range(lo,hi+1):
                        totals[0] += 1
                        if v > 0:
                            totals[1] += 1
                            totals[2] += int(p < 0)
                            row = (p,v,a,b0,b1,c0,c1)
                            if best is None or row < best:
                                best = row
                            if local is None or row < local:
                                local = row
                        # Exact forward differences in a.
                        v += 3*a*(a+1)+1-3*s2
                        p += C(a-1,2)-sC
        by_b.append(None if local is None else local[0])
    print("m",m,"counts",totals,"min(P,V,a,b0,b1,c0,c1)",best,
          "min P by b1",by_b,flush=True)

print("control",amin(4,0,1,2,2),data(4,6,0,1,2,2))
assert data(4,6,0,1,2,2) == (40,10)
for m in range(3,9):
    search(m,8)
```
