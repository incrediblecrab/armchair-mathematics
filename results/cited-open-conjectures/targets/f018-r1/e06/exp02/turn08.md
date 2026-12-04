```python
from functools import cache
from math import comb
from fractions import Fraction

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def kernel(N, d):
    k, L = 2*N, 4*N-d
    return [(m, w) for m in range(min(k,d)+1)
            if (w := C(k,m)*sum(C(k,j)*C(k,d-m-j)*C(L+j,k)
                                for j in range(max(0,d-m-k), min(k,d-m)+1)))]

def row(N, H, L, kernel):
    gamma = [sum(w*C(m+t,m)*C(L+m,H-t) for m,w in kernel)
             for t in range(min(5*N,H)+1)]
    by_i = [C(3*N,i)*sum(C(2*N,t-i)*gamma[t]
                          for t in range(i,min(i+2*N+1,len(gamma))))
            for i in range(min(3*N,H)+1)]
    return [sum(w*C(H-i,q) for i,w in enumerate(by_i[:H-q+1]))
            for q in range(H+1)]

# At fixed d, the smallest feasible v is f=max(0,d-2N).
# At H*=9N-f all labels must be selected and only m=d-f survives.
# Test the predicted full support and the sharp minimum separately for each d.
slices = nonempty = triples = sharp_edges = off_edge_equalities = 0
for N in range(1,9):
    for d in range(4*N+1):
        k, L = 2*N, 4*N-d
        ker = kernel(N,d)
        v = max(0,d-k)
        hmax, rmax = 9*N-v, 6*N-v
        lo, hi = rmax//2, (rmax+1)//2
        num, den = (lo+1)*(hi+1), lo*hi
        edge_scale = C(k,d-v)*C(5*N+d-v,d-v)*sum(
            C(k,j)*C(k,v-j)*C(L+j,k) for j in range(v+1))
        slices += 1
        for H in range(2,9*N+2):
            a = row(N,H,L,ker)
            if H > hmax:
                assert not any(a)
                continue
            nonempty += 1
            r = min(H,rmax)
            assert all(a[:r+1]) and not any(a[r+1:])
            if H == hmax:
                assert a == [edge_scale*C(r,q) for q in range(H+1)]
                sharp_edges += 1
            for q in range(1,r):
                left,mid,right = a[q-1:q+2]
                gap = den*mid**2 - num*left*right
                assert gap >= 0, (N,d,H,q)
                triples += 1
                if H == hmax:
                    assert (gap == 0) == (q in (lo,hi))
                elif gap == 0:
                    off_edge_equalities += 1
            if (N,d,H) == (2,6,16):
                q = lo
                center = (d-9*N+q,4*N-H-d,H-4*N,3*N-H,3*N,d-4*N)
                cert = [C(k,N)*x for x in a[q-1:q+2]]
                print("boundary with d>2N: center, triple, ratio:",
                      center, cert, Fraction(cert[1]**2,cert[0]*cert[2]))
print("defect slices, nonempty rows, triples, sharp boundaries, off-boundary equalities:",
      slices, nonempty, triples, sharp_edges, off_edge_equalities)
```
