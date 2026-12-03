```python
from math import comb, lcm
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from time import monotonic

# Differentiate only the free-source pair containing sink 0. At t=0
# the q-1 available free rows vanish in columns 0,...,s. The fixed
# rows also vanish in column 0; derivatives of fixed rows contribute
# zero because there is no q-row free minor at t=0.
@lru_cache(maxsize=6)
def tail_weights(D):
    den = lcm(*range(1,D+1))
    w = [0]*D
    acc, choose = 0, 1
    for t in range(D,0,-1):
        acc += (1 if t%2 else -1)*choose*(den//t)
        w[t-1] = acc
        choose = choose*t//(D-t+1)
    return den,w

def pair_derivatives(L,s):
    p = L[0]
    D = p+L[1]
    den,w = tail_weights(D)
    weighted = []
    v = 1
    for e in range(D-s):
        weighted.append(w[e+s]*v)
        v = v*(p+e)//(e+1)
    R = [Q(0)]
    for j,y in enumerate(L[1:],1):
        v, total = comb(y-1+j,j), 0
        for e,wv in enumerate(weighted):
            total += wv*v*((p-y)*e+p*j)
            v = v*(y+j+e)//(j+e+1)
        R.append(Q(total,den*p*y))
    return R

def linear_function(L,s):
    r = len(L)
    assert (r-s)%2==0 and r-s>=2
    R = pair_derivatives(L,s)
    # Summing the (q-2)-minors of the q-1 available rows amounts to
    # wedging consecutive row sums. These have unit pivots at s+1,...,r-2.
    H = [0]*(r-1)+[1]
    for j in range(r-2,s,-1):
        H[j] = -sum(H[k]*(comb(L[k]-1+k-j,k-j)+comb(L[k]-2+k-j,k-j-1))
                    for k in range(j+1,r))
    tail = sum(R[j]*H[j] for j in range(s+1,r))
    def eval_at(M):
        h = H[:]
        for j in range(s,0,-1):
            x = M[j-1]
            assert x <= L[j]
            h[j] = -sum(h[k]*comb(L[k]-x+k-j,k-j)
                        for k in range(j+1,r) if L[k]>=x)
        return (-1)**s*(tail+sum(R[j]*h[j] for j in range(1,s+1)))
    return eval_at

checks = [
    ((8,6,4,2),(3,1),Q(1,280)),
    ((9,8,6,4,2),(2,),Q(17483,12252240)),
    ((72,54,36,18),(36,18),Q(835061747816872669140042186381225770783,
                                 3436412702146078976498610051036863173369641000)),
    ((57,56,20,18,16),(2,),Q(1124594955656237544091773131989,
                               23543991431612252494023321430316292600)),
]
for L,M,w in checks:
    v = linear_function(L,len(M))(M)
    assert v==w,(L,M,v,w)
print("independent derivative agrees on all four interpolation checks",flush=True)

def logfloor(z):
    assert z>0
    n,d = z.as_integer_ratio()
    k = n.bit_length()-d.bit_length()
    return k-int((n < d<<k) if k>=0 else (n<<-k < d))

def check(L,M,z):
    if z<0:
        print("NEGATIVE LINEAR",L,M,z,flush=True)
        raise SystemExit

def two(r,aa):
    best = None
    tied = maxcorner = covered = 0
    for a in aa:
        L = tuple(a*j for j in range(r,0,-1))
        bc = list(product((L[3]+1,L[2]),((L[4] if r>4 else 0)+1,L[3])))
        evaluate = linear_function(L,2)
        W = [evaluate(M) for M in bc]
        for M,z in zip(bc,W):
            check(L,M,z)
        if a==2:
            assert all(z==Q(1,r*comb(2*r,r)) for z in W),(r,W)
        w = min(W)
        tied += len(set(W))==1
        maxcorner += w==W[-1]
        covered += a*a
        rec = (w,a,bc[W.index(w)])
        if best is None or rec<best:
            best=rec
    w,a,M=best
    print("r",r,"a ranges", (min(aa),max(aa)), "scales",len(aa),
          "covered notches",covered,"all equal",tied,"min at upper/upper",maxcorner,
          "smallest corner at",a,M,"floor(log2(min))",logfloor(w) if w else "zero",
          flush=True)

start = monotonic()
for r,hi,extra in [(4,70,(96,128,192,256)),(6,40,(64,96,128)),
                   (8,25,(40,64,96)),(10,18,(24,40,64)),
                   (12,14,(20,32,48)),(14,10,(16,24,40)),(16,8,(12,20,32))]:
    two(r,list(range(2,hi+1))+list(extra))
for r in (18,20,24,28,32,40,48,64):
    two(r,[2,3,4,6,8,12])
print("two-notch time",round(monotonic()-start,1),flush=True)

ms = list(range(1,65))+[80,100,128]
best = None
for m in ms:
    L = tuple(m*j for j in range(5,0,-1))
    f = linear_function(L,1)
    z = f((4*m,))
    assert z==f((3*m+1,))
    check(L,(4*m,),z)
    if best is None or z<best[0]:
        best = z,m
print("scaled five-row",len(ms),"scales",sum(ms),"notches",
      "minimum at m",best[1],"floor(log2(min))",logfloor(best[0]),flush=True)

bs = list(range(2,33))+[40,50,64,80]
gaps = [6,8,12,24,48,96,192]
best, num, interior_min, tied = None, 0, 0, 0
for b in bs:
    for gap in gaps:
        a = b+gap
        L = (a+1,a,b+4,b+2,b)
        f = linear_function(L,1)
        W = [f((m,)) for m in range(2,b+1)]
        for m,z in enumerate(W,2):
            check(L,(m,),z)
        w = min(W)
        interior_min += w<min(W[0],W[-1])
        tied += w==W[0]==W[-1]
        num += len(W)
        rec = (w,a,b,2+W.index(w))
        if best is None or rec<best:
            best=rec
print("cubic five-row",num,"notches","strict interior minima",interior_min,
      "both endpoints tied for min",tied,"minimum at a,b,m",best[1:],
      "floor(log2(min))",logfloor(best[0]),"elapsed",round(monotonic()-start,1))
```
