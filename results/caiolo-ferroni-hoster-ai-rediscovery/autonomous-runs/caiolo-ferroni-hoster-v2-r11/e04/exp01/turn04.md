```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import comb
from fractions import Fraction

# Independent unweighted flag transfer: the lift of the last flat before
# the apex enters is the graph of one linear functional on that flat.
@lru_cache(None)
def flag_map(r):
    L = [[Counter() for j in range(r+1)] for i in range(r//2+1)]
    for T in range(1 << (r-1)):
        if T & (T << 1):
            continue
        D = ((1 << r)-1) ^ T
        I = D
        while True:
            sign = (-1)**((D ^ I).bit_count())
            ends = [0]+[k for k in range(1,r+1) if I >> (k-1) & 1]+[r+1]
            gaps = [b-a for a,b in zip(ends,ends[1:])]
            for j in range(len(gaps)):
                e = gaps[:]
                e[j] -= 1
                partial = list(accumulate(v for v in e if v))
                K = sum(1 << (v-1) for v in partial[:-1])
                L[T.bit_count()][ends[j]][K] += sign
            if I == 0:
                break
            I = (I-1) & D
    return [[tuple((k,c) for k,c in col.items() if c) for col in row] for row in L]

def polys(f,r):
    return [[sum(f[k]*c for k,c in col) for col in row] for row in flag_map(r)]

@lru_cache(None)
def gauss(n,k,s):
    if k==0 or k==n:
        return 1
    return gauss(n-1,k,s)+s**(n-k)*gauss(n-1,k-1,s)

@lru_cache(None)
def endpoint_gammas(r,s):
    f = []
    for I in range(1 << (r-1)):
        v,n = 1,r
        for i in range(r-1,0,-1):
            if I >> (i-1) & 1:
                v *= gauss(n,i,s)
                n = i
        f.append(v)
    # First endpoint scaled by s+1 to clear denominator.
    return polys([(2 if I&1 else s+1)*v for I,v in enumerate(f)],r),polys(f,r)

def qshift(p,s):
    return [sum(c*comb(i,j)*s**(i-j) for i,c in enumerate(p) if i>=j)
            for j in range(len(p))]

scales = {4:((3,4),),6:((7,16),(3,2)),8:((11,32),(2,3),(2,1))}

@lru_cache(None)
def data(r,s):
    d = r//2
    out = []
    for G in endpoint_gammas(r,s):
        rows = [qshift(p,s) for p in G]
        out.extend([rows[0],rows[d]])
        for i,(a,b) in enumerate(scales[r],1):
            w = [(-a*s)**k*b**(d-k) for k in range(d+1)]
            out.append([(-1)**i*sum(c*z for c,z in zip(col,w)) for col in zip(*rows)])
    return out

def differences(values):
    out=[]
    while values:
        out.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    return out

# Every flag count is polynomial in s of degree <= binom(r,2).
# The scaled low-density endpoint costs one degree, replacing q by s+y
# costs <=r, and evaluating at t=-as/b costs <=r/2.
def certify(r,s0):
    D = comb(r,2)+1+r+r//2
    vals = [data(r,s) for s in range(s0,s0+D+3)]
    smallest = None
    nonzeros = 0
    for i in range(len(vals[0])):
        for j in range(r+1):
            v = differences([z[i][j] for z in vals])
            assert v[D+1:] == [0,0]
            v = v[:D+1]
            if min(v)<0 or (j in (0,r) and v[0]<=0):
                return False,(i,j,min(v),v[0])
            nz = [z for z in v if z]
            nonzeros += len(nz)
            if nz:
                smallest = min(nz) if smallest is None else min(smallest,min(nz))
    return True,(D,nonzeros,smallest)

def finite_cuts(r,s):
    d=r//2
    cols=[]
    for G in endpoint_gammas(r,s):
        rows=[qshift(p,s) for p in G]
        for i in (0,d):
            assert min(rows[i])>=0 and min(rows[i][0],rows[i][-1])>0
        cols.extend(zip(*rows))
    out=[]
    for e in range(-10,s.bit_length()+8):
        for m in range(32,64):
            u=-Fraction(m*2**max(e,0),32*2**max(-e,0))
            a,b=u.numerator,u.denominator
            w=[a**i*b**(d-i) for i in range(d+1)]
            if all((-1)**(1+len(out))*sum(c*z for c,z in zip(col,w))>0 for col in cols):
                out.append(u)
                if len(out)==d-1:
                    return tuple(map(str,out))
    return None

for r in (4,6,8):
    for s0 in range(2,65):
        ok,details=certify(r,s0)
        if ok:
            break
    print("r",r,"symbolic certificate",ok,"first threshold",s0,
          "scales of negative cuts",scales[r],
          "(degree bound, nonzero forward differences, least positive difference)",details)
    print("exceptional small integer s and rational cuts",
          [(s,finite_cuts(r,s)) for s in range(2,s0)],flush=True)
    s=7
    V=gauss(r,1,s)
    N=V-(s-1)**(r-1)
    lo,hi=endpoint_gammas(r,s)
    w=Fraction((s+1)*N-2*V,(s-1)*V)
    actual=[[Fraction(c,s+1)*(1-w)+e*w for c,e in zip(p,h)] for p,h in zip(lo,hi)]
    assert all(c.denominator==1 for p in actual for c in p)
    print("independent unweighted transfer, coordinate-hyperplane union, s=q=7:",
          [int(sum(c*s**j for j,c in enumerate(p))) for p in actual],flush=True)
```
