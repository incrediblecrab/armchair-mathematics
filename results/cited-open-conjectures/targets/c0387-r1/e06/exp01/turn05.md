```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, gcd, prod
import random
import numpy as np

# Dense interfaces minus independently chosen matchings. In layer i normalize
# heights modulo constants. On its braid fan, dense cost is the sum of gaps.
# A missing (u,v) saves min(bottom gap, next layer's top gap) iff u is the
# unique bottom and v the unique top. Width >=3 makes the two gaps in a
# layer distinct. Thus active pairs of gaps are disjoint in every chamber.
# Bisect each such 2-cone at the sum of its rays: the new ray has cost 1.
# An edge subdivision contributes z * Gamma(link); compatible marked edges
# fix distinct extrema in their layers. Check the resulting formula against
# direct integer elimination on the ORIGINAL directed inequalities.
rng = random.Random(261006420)

def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return tuple(v)

@lru_cache(None)
def eu(p):
    if p==1:
        return (1,)
    old=eu(p-1)
    return tuple((i+1)*(old[i] if i<len(old) else 0)
                 + ((2*p-4*i)*old[i-1] if i else 0)
                 for i in range((p-1)//2+1))

@lru_cache(None)
def link(shape,mask):
    p=(1,)
    for i,a in enumerate(shape):
        j=(i-1)%len(shape)
        p=conv(p,eu(a-((mask>>i)&1)-((mask>>j)&1)))
    return p

def formula(shape, holes):
    r=len(shape)
    mult=Counter()
    for sel in product(*[[(None,None),*E] for E in holes]):
        if any(sel[i][0] is not None and sel[i][0]==sel[i-1][1] for i in range(r)):
            continue
        mask=sum((u is not None)<<i for i,(u,v) in enumerate(sel))
        mult[mask]+=1
    ans=[0]*((sum(shape)-r)//2+1)
    for mask,c in mult.items():
        shift=mask.bit_count()
        for j,x in enumerate(link(shape,mask)):
            ans[j+shift]+=c*x
    return tuple(ans)

def masks(shape,holes):
    inc,out=[],[]
    for i,a in enumerate(shape):
        b=shape[(i+1)%len(shape)]
        E=set(holes[i])
        inc.append([[u for u in range(a) if (u,v) not in E] for v in range(b)])
        out.append([[v for v in range(b) if (u,v) not in E] for u in range(a)])
    return inc,out

@lru_cache(None)
def box(widths):
    return np.indices(widths,dtype=np.int16).reshape(len(widths),-1)

def direct(shape,data,k):
    inc,out=data
    r=len(shape)
    a=shape[0]
    n=sum(shape)
    # Any consecutive two transitions compose to the full relation because
    # an intermediate layer has >=3 vertices and at most two are forbidden.
    # Hence a full lap bounds the span of layer A by k. Taking min A=0
    # enumerates exactly one representative per simultaneous translation.
    AV=box((k+1,)*a)
    total=0
    for A in AV[:,AV.min(axis=0)==0].T:
        Hi=np.array([A[S].min() for S in inc[0]])
        Lo=np.array([A[S].max()-k for S in out[-1]])
        if r==2:
            total+=prod(max(0,int(x)) for x in 1+Hi-Lo)
        elif r==3:
            low=int(A.max())-k
            B=box(tuple(int(x-low+1) for x in Hi))+low
            assert B.shape[1]*(2*k+1)**shape[2]<2**63
            v=np.ones(B.shape[1],dtype=np.int64)
            for S,l in zip(inc[1],Lo):
                v*=np.maximum(0,1+B[S].min(axis=0)-l)
            total+=int(v.sum())
        else:
            assert r==4
            low=int(A.max())-k
            C=box((1-low,)*shape[2])+low
            assert C.shape[1]*(2*k+1)**(shape[1]+shape[3])<2**63
            v=np.ones(C.shape[1],dtype=np.int64)
            for S,h in zip(out[1],Hi):
                v*=np.maximum(0,1+h-C[S].max(axis=0))
            for S,l in zip(inc[2],Lo):
                v*=np.maximum(0,1+C[S].min(axis=0)-l)
            total+=int(v.sum())
    return total

def gamma(n,s,L):
    g=[]
    for i in range(len(L)):
        h=sum((-1)**j*comb(n,j)*L[i-j] for j in range(i+1))
        g.append(h-sum(comb(s-2*j,i-j)*z for j,z in enumerate(g)))
    return tuple(g)

def negrooted(g):
    def trim(p):
        while p and not p[-1]:
            p.pop()
        d=gcd(*p)
        return [v//d for v in p] if d>1 else p
    f=trim(list(g))
    if len(f)<=2:
        return True
    seq=[f,trim([i*f[i] for i in range(1,len(f))])]
    while True:
        a,b=seq[-2:]
        a=a[:]
        while len(a)>=len(b):
            shift=len(a)-len(b)
            c=a[-1] if b[-1]>0 else -a[-1]
            a=[abs(b[-1])*x for x in a]
            for j,y in enumerate(b):
                a[shift+j]-=c*y
            a=trim(a)
        if not a:
            break
        seq.append([-y for y in a])
    def changes(v):
        signs=[x>0 for x in v if x]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    roots=changes([(-1)**(len(p)-1)*p[-1] for p in seq])-changes([p[0] for p in seq])
    return roots==len(f)-len(seq[-1])

for shape,reps,checks in [((3,4),160,14),((4,5),160,14),((3,4,5),200,12),
                           ((4,4,5),200,8),((3,3,4,5),260,10),
                           ((3,4,3,5),260,10),((4,5,4,5),260,3),
                           ((3,4,5,3,4),100,0),((4,5,3,4,5,3),80,0)]:
    hist=Counter()
    s=sum(shape)-len(shape)
    for rep in range(reps):
        H=[]
        for i,a in enumerate(shape):
            b=shape[(i+1)%len(shape)]
            m=rng.randint(1,min(a,b))
            H.append(list(zip(rng.sample(range(a),m),rng.sample(range(b),m))))
        g=formula(shape,H)
        if rep<checks:
            data=masks(shape,H)
            L=[direct(shape,data,k) for k in range(s//2+1)]
            actual=gamma(sum(shape),s,L)
            assert actual==g,(shape,H,L,actual,g)
            if rep==0 and shape==(3,4,3,5):
                print("independent_example",shape,H,L,g,flush=True)
        hist[g]+=1
    print(shape,"formula",reps,"full_direct_checks",checks,"distinct",len(hist),
          "minima",tuple(map(min,zip(*hist))),"nonreal",sum(q for g,q in hist.items()
          if not negrooted(g)),flush=True)

shape=(11,13,12,15)
H=[[(j,(a*j+b)%shape[(i+1)%4]) for j in range(min(shape[i],shape[(i+1)%4]))]
   for i,(a,b) in enumerate(((5,1),(5,4),(7,2),(3,7)))]
g=formula(shape,H)
print("large_matching_family_member",shape,"s",sum(shape)-4,
      "gamma1",g[1],"last_three",g[-3:],"negative_rooted",negrooted(g),flush=True)
```
