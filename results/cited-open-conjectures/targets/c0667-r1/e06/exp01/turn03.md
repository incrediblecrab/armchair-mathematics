```python
from decimal import Decimal as D, localcontext
from math import isqrt, sqrt
from scipy.linalg import eigh_tridiagonal

# The folded comet matrices are paths with squared edge weights k,1,...,1
# (omit k if zero), and an additional final weight 2 in the symmetric sector.
def path_top(edges, bits):
    edges = tuple(edges)
    B = 1 << bits
    x0 = eigh_tridiagonal([0.]*(len(edges)+1), [sqrt(e) for e in edges],
                           eigvals_only=True, select='i',
                           select_range=(len(edges), len(edges)))[0]
    with localcontext() as ctx:
        ctx.prec = bits//3 + 35
        x = D.from_float(float(x0))
        for _ in range(5):
            f0,f1,v0,v1 = D(1),x,D(0),D(1)
            for e in edges:
                f0,f1,v0,v1 = f1,x*f1-e*f0,v1,f1+x*v1-e*v0
            x -= f1/v1
        guess = int(x*B)
    # Floating and Decimal arithmetic have no role in the certificate.
    def above(X):
        a,b = 1,X
        if b <= 0: return False
        for e in edges:
            a,b = b,X*b-((e*a) << (2*bits))
            if b <= 0: return False
        return True
    l,u = guess-2,guess+2
    step = 4
    while above(l):
        l -= step
        step *= 2
    while not above(u):
        u += step
        step *= 2
    while u-l>1:
        m = (l+u)//2
        if above(m): u=m
        else: l=m
    return l,u

def all_comets(h):
    M = max([(k-1)**(2*h-2*k-1) for k in range(3,h)]+[1])
    bits = 64+(M.bit_length()+1)//2
    gaps = []
    for k in range(h):
        edges = ([k] if k else []) + [1]*(h-k-1)
        l,u = path_top(edges,bits)
        L,U = path_top(edges+[2],bits)
        gaps.append((L-u,U-l))
    return min(g[0] for g in gaps), min(g[1] for g in gaps), bits

# After moving all but t exceptional parent edges, each component on
# exceptional vertices has one edge to a host. At x>=2 its response
# is <= |component|/x: use Lemma 4.3's rooted resolvent estimate,
# valid since size<=t<=3<x^2. Consolidation at a common host therefore
# only requires checking t LEAVES at that host. All these stars are
# themselves allowed compressed shapes, so this loses nothing above 2.
bitsR = 23
B = 1 << bitsR
def radius(h,d,t):
    b = h-1-d-t                 # ordinary hub leaves
    def above(X):
        # Base is hub 0 with b leaves and path 0,...,d.
        # L[j]/X is its scaled path prefix determinant after leaf elimination.
        L = [X,X*X-(b << (2*bitsR))]
        if L[-1]<=0: return False
        for _ in range(d):
            y = X*L[-1]-(L[-2] << (2*bitsR))
            if y<=0: return False
            L.append(y)
        P = [1,X]
        for _ in range(2,d+1):
            P.append(X*P[-1]-(P[-2] << (2*bitsR)))
        # Retained leaves at a path host i change only diagonal i.
        threshold = (X*L[-1]-1)//(t << (2*bitsR))
        if any(L[i]*P[d-i] > threshold for i in range(1,d+1)):
            return False
        # Alternatively the host is one ordinary hub leaf.
        if b and L[-1]*(X*X-(t << (2*bitsR))) <= (t*P[d] << (4*bitsR)):
            return False
        return True
    if above(2*B): return 2*B
    l,u = 2*B,(isqrt(h-1)+2)*B
    assert above(u)
    while u-l>1:
        m = (l+u)//2
        if above(m): u=m
        else: l=m
    return u

# Largest integer s certified by the strict bucket inequality at R=X/B.
def cutoff(d,X,U,bits):
    N = [1,X]
    for _ in range(2,d+1):
        N.append(X*N[-1]-(N[-2] << (2*bitsR)))
    total = sum((N[i] << ((d-i)*bitsR))**2 for i in range(d,-1,-2))
    E = (1 << ((2*d+1)*bitsR+2*bits))-1
    return (E//(U*((X << bits)+B*U))-total)//(N[d]**2)

def run():
    totals = [0,0,0]
    outputs = {}
    for h in range(2,100):
        Glo,U,bits = all_comets(h)
        assert Glo>0 and U-Glo<=2
        o2,o3 = [],[]
        count = 0
        for d in range(h-1):
            q = h-1-d
            hi = q-(d==0)
            count += hi
            for t,lo,high in [(1,1,min(1,hi)),(2,2,hi)]:
                if lo>high: continue
                bound = cutoff(d,radius(h,d,t),U,bits)
                start = max(lo,bound+1)
                if start>high: continue
                o2.append((d,start,high))
                end2 = min(2,high)
                if start<=end2:
                    o3.append((d,start,end2))
                if high>=max(3,start):
                    c3 = cutoff(d,radius(h,d,3),U,bits)
                    s3 = max(3,start,c3+1)
                    if s3<=high: o3.append((d,s3,high))
        totals[0] += count
        totals[1] += sum(b-a+1 for d,a,b in o2)
        totals[2] += sum(b-a+1 for d,a,b in o3)
        if o2:
            outputs[h] = (o2,o3)
    print("All h=2..99: positive-s buckets, two-retention survivors, three-retention survivors:",totals)
    print("Ranges are (d, first s, last s), inclusive. h=1 has only the path.")
    print("Two-retention survivors per h:",
          [(h,sum(b-a+1 for d,a,b in x)) for h,(x,y) in outputs.items()])
    for h,(x,y) in outputs.items():
        if y: print("after three:",h,y)
run()
```
