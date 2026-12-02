```python
from functools import cache
from math import comb, gcd
from fractions import Fraction

@cache
def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return tuple(v)

@cache
def term(p,gap,aug):
    d=gap-1+int(aug)
    return conv(p,tuple((-1)**(gap+1+i)*C(d-i,i) for i in range(d//2+1)))

def accumulate(d,terms):
    v=[0]*(d//2+1)
    for w,p in terms:
        for i,x in enumerate(p):
            v[i]+=w*x
    return tuple(v)

@cache
def boolean(j):
    return (1,) if not j else accumulate(j,((C(j,i),term(boolean(i),j-i,True)) for i in range(j)))

@cache
def saturated(k,h,t):
    d=k+t
    return accumulate(d,
        [(C(h,i)*C(t,j),term(boolean(i+j),d-i-j,True))
         for i in range(k) for j in range(t+1)]
        +[(C(t,j),term(saturated(k,h,j),t-j,True)) for j in range(t)])

@cache
def U(r,n):
    return accumulate(r-1,((C(n,j),term(boolean(j),r-j,False)) for j in range(r)))

@cache
def delta_t(r,k,h,t):
    return accumulate(r-1,
        [(1,term(saturated(k,h,t),r-k-t,False))]
        +[(-C(h,j),term(boolean(j+t),r-j-t,False)) for j in range(k,r-t)])

def allocated(r,k,a,b):
    d=r-1
    h=k+1+a
    o=r-k+b
    n=h+o
    L=sum(C(h,j)*C(o,d-j) for j in range(k,d+1))
    D=accumulate(d,((C(o,t),delta_t(r,k,h,t)) for t in range(r-k)))
    # A d-subset reaches at most one cap. If all the capacity it consumes
    # were allocated to this block, its numerator would be L*U+C(n,d)*D.
    return tuple(L*x+C(n,d)*y for x,y in zip(U(r,n),D))

def diffs(grid):
    # grid[a][b] on a+b <= D -> mixed Newton coefficient vectors.
    def diff(row):
        return [tuple(y-x for x,y in zip(p,q)) for p,q in zip(row,row[1:])]
    rows=[]
    for row in grid:
        s=[]
        while row:
            s.append(row[0])
            row=diff(row)
        rows.append(s)
    for j in range(len(rows)):
        col=[row[j] for row in rows if len(row)>j]
        i=0
        while col:
            yield i,j,col[0]
            col=diff(col)
            i+=1

def primitive(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g else ()

def ev(p,z):
    a,b=z.numerator,z.denominator
    return sum(c*(-a)**i*b**(len(p)-1-i) for i,c in enumerate(p))

assert U(3,4)==(3,5) and U(5,5)==(1,22,16)
for r in range(5,13):
    d=r-1
    m=d//2
    degree=2*d
    coeffs={}
    anchors=set()
    raw=0
    def insert(p,origin,anchor):
        global raw
        v=primitive(p)
        if v:
            raw+=1
            coeffs.setdefault(v,origin)
            if anchor:
                anchors.add(v)
    # Include the unused d-subset capacity, which contributes the uniform vector.
    for i,j,p in diffs([[U(r,r+a)] for a in range(d+1)]):
        insert(p,("uniform",i),i==0)
    for k in range(1,r):
        grid=[[allocated(r,k,a,b) for b in range(degree+1-a)] for a in range(degree+1)]
        expansion=list(diffs(grid))
        A,B=2*d+3,2*d+5
        assert allocated(r,k,A,B)==accumulate(d,((C(A,i)*C(B,j),p) for i,j,p in expansion))
        for i,j,p in expansion:
            insert(p,(k,i,j),i==j==0)
    bad=[(origin,p) for p,origin in coeffs.items() if min(p)<0]
    # A strict anchor and weak signs on every mixed difference suffice.
    start=all(p[0]>=0 and (p not in anchors or p[0]>0) for p in coeffs)
    finish=all(p[-1]>=0 and (p not in anchors or p[-1]>0) for p in coeffs)
    probes=sorted({Fraction(2)**e*Fraction(16+j,16)
                   for e in range(-2*r,2*r+1) for j in range(16)})
    separators=[]
    stages=[]
    for stage in range(1,m):
        s=(-1)**stage
        best=None
        for z in probes:
            if separators and z<=separators[-1]:
                continue
            if any(s*ev(p,z)<=0 for p in anchors):
                continue
            misses=0
            for p in coeffs:
                if s*ev(p,z)<0:
                    misses+=1
                    if best is not None and misses>=best[0]:
                        break
            if best is None or misses<best[0]:
                best=(misses,z)
            if misses==0:
                break
        stages.append(best)
        if best is None or best[0]:
            break
        separators.append(best[1])
    print("r",r,"nonzero differences",raw,"distinct rays",len(coeffs),
          "anchor rays",len(anchors),"endpoint signs",(start,finish),
          "negative-coordinate rays",len(bad),"stages",stages,
          "all-cap-packing certificate",start and finish and len(separators)==m-1,
          flush=True)
    if bad:
        print("first negative-coordinate difference:",bad[0],flush=True)
```
