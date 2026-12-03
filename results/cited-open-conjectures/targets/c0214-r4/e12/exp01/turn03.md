```python
from math import comb, lcm
from fractions import Fraction
from functools import lru_cache
from time import monotonic

def extend(L,M,e,h):
    s = L[0]+e
    return (tuple(range(s+h,s,-1))+(s,s-1)+L[2:],
            tuple(range(s+h-2,s-2,-1))+M)

@lru_cache(maxsize=512)
def derivative_weights(D):
    den = lcm(*range(1,D+1))
    return den, [0]+[(-1)**(v-1)*comb(D,v)*(den//v) for v in range(1,D+1)]

@lru_cache(maxsize=512)
def binom_sequence(k,delay,last):
    # C(z-delay+k,k) for z=0,...,last, with initial zeros.
    a = [0]*delay+[1]
    for v in range(1,last-delay+1):
        a.append(a[-1]*(v+k)//v)
    return a[:last+1]

def path_slope(L,M):
    r,k = len(L),len(M)
    d = r-k
    assert d>=1 and all(L[i]>M[i] and L[i+1]>=M[i] for i in range(k))
    # Row i (one-based) is a north/east lattice path to (L_i,t+i-1).
    # If M_i>0 its source is (M_i,i). Otherwise the first east step
    # encodes the free diagonal entry: begin after that step at (1,y),
    # taking d distinct increasing y in [k+1,t+r-1].
    #
    # At t=0 there are only d-1 free sources, so every summed d-minor
    # vanishes. For the slope alone all k fixed-source rows can be frozen
    # at t=0. Their first nonzero entry is 1 at column i+1.
    free = [0]+list(range(k+1,r))
    kernel = [[0]*r for _ in free]
    for g,j in zip(kernel,free):
        g[j]=1
    for i in range(k-1,-1,-1):
        edges = [(j,comb(L[j]-M[i]+j-i-1,j-i-1))
                 for j in range(i+2,r) if L[j]>=M[i]]
        for g in kernel:
            g[i+1] = -sum(a*g[j] for j,a in edges)

    # Sum of d distinct path-column degrees, plus d summations.
    D = sum(L[:d])
    last = D+d-1
    q = []
    for g in kernel:
        a = [0]*(last+1)
        for j,c in enumerate(g):
            if c:
                b = binom_sequence(L[j]-1,r-1-j,last)
                a = [u+c*v for u,v in zip(a,b)]
        q.append(a)

    # Exterior minors aggregated over descending z=t+r-1-y.
    full = (1<<d)-1
    steps = []
    for mask in range(full,0,-1):
        cols = [j for j in range(d) if mask>>j&1]
        steps.append((mask,[(j,mask^(1<<j),(-1)**i) for i,j in enumerate(cols)]))
    sums = [1]+[0]*full
    values = [0] if d==1 else []
    sign = (-1)**k  # moving pivot columns 2,...,k+1 to the front
    for z,row in enumerate(zip(*q)):
        for mask,minor in steps:
            sums[mask] += sum(s*row[j]*sums[sub] for j,sub,s in minor)
        if z>=d-2:
            values.append(sign*sums[full])
    assert len(values)==D+2 and values[0]==0
    den,w = derivative_weights(D)
    ans = Fraction(sum(x*y for x,y in zip(values,w)),den)
    # Verify an unused evaluation against degree D.
    assert sum((-1)**v*comb(D+1,v)*x for v,x in enumerate(values))==0
    return ans

cores = [
    ((5,4,2,1),(2,)),
    ((8,7,5,4,2,1),(5,4,2)),
    ((9,8,7,5,4,2,1),(7,5,3,2)),
    ((9,8,6,5,3,2,1),(6,4,3,1)),
    ((11,10,8,6,5,3,2,1),(8,6,4,3)),
    ((12,11,9,8,6,4,3,1),(9,7,5,3,1)),
    ((15,14,12,10,8,7,5,3,2,1),(12,9,7,5,3,1)),
    ((17,16,13,12,10,8,6,4,3,1),(14,11,9,7,5,3)),
]
expected = [
    Fraction(1751936309562841891,603757618294750240350386677320),
    Fraction(547258286006294116,1568975389647541743015807483825),
    Fraction(6609573346212270871,37655409351541001832379379611800),
    Fraction(100861348663096717,583804796147922509029137668400),
]
for (L,M),val in zip(cores,expected):
    got=path_slope(*extend(L,M,16,16))
    print("independent paths vs pair transfer",L,got,got==val,flush=True)
    assert got==val

axis = (2,3,5,8,13,21,32,48,64)
arms = sorted({(e,h) for e in axis for h in axis} |
              {(2,96),(96,2),(4,80),(80,4),(24,72),(72,24)})
start=monotonic()
glob=None
total=0
for L,M in cores:
    vals={}
    for e,h in arms:
        val=path_slope(*extend(L,M,e,h))
        vals[e,h]=val
        if val<=0:
            print("NONPOSITIVE",L,M,e,h,extend(L,M,e,h),val,flush=True)
            raise SystemExit
    key=min(vals,key=vals.get)
    g=(vals[key],L,M,key)
    glob=min(glob,g) if glob is not None else g
    total+=len(vals)
    increases=sum(vals[e,h]<vals[f,j] for e,h in vals for f,j in vals
                  if (e==f and h<j) or (h==j and e<f))
    print("CORE",L,M,"positive slopes",len(vals),"min",key,str(vals[key]),
          "increases",increases,"(2,96) vs (96,2)",
          (vals[2,96]>vals[96,2])-(vals[2,96]<vals[96,2]),
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>200:
        break
print("TOTAL",total,"least slope/core/arms",glob,flush=True)
```
