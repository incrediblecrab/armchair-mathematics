```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb

# Odd-zero certificate on N=4s+1 indexed terms of rank s.
# Over F3 the zero-sum indicator f on the Boolean cube has degree <=2s:
# f(x)=prod_i (1-(sum_j g_ij*x_j)^2). Multiplying by the all-coordinate
# parity character moves its Fourier support into degrees >=2s+1.
# Thus f(0) is recovered from 2*f restricted to odd subsets by projecting
# onto degrees <=2s. The Fourier kernel at subset size l has the weight below.
@lru_cache(None)
def odd_layers(s):
    N=4*s+1
    return tuple(l for l in range(1,N+1,2)
                 if sum((-1)**i*comb(l-1,i)*comb(N-l,2*s-i)
                        for i in range(max(0,2*s-(N-l)),min(2*s,l-1)+1))%3)

types=((0,0),(1,0),(1,1),(2,0),(2,1))
def shapes(d,r):
    def rec(j,left,n,acc):
        if j==5:
            if not left: yield acc+(r-n,)
            return
        cost=4-sum(types[j])
        for a in range(min(left//cost,r-n)+1):
            yield from rec(j+1,left-cost*a,n+a,acc+(a,))
    yield from rec(0,d,0,())

local={}
for a,b in types+((2,2),):
    opts=set()
    for z in range(3):
        lengths=sorted({x+y for x in range(a+1) for y in range(b+1) if (x-y+z)%3==0})
        if lengths: opts.add((min(lengths),max(lengths),int(any(y==x+1 for x,y in zip(lengths,lengths[1:])))))
    local[a,b]=opts

@lru_cache(None)
def states(sh):
    if not any(sh): return {(0,0,0)}
    j=next(i for i,v in enumerate(sh) if v)
    prev=sh[:j]+(sh[j]-1,)+sh[j+1:]
    return {(a+l,b+u,p|q) for a,b,p in states(prev)
            for l,u,q in local[(types+((2,2),))[j]]}

# For r>=19 and d<=11, every admissible profile straddles K.
# A (2,0) axis costs at most 2 in the minimum; all other axes cost <=1.
# The decrease from 3r in the maximum is <=floor(3d/2).
for r in (10,19,28):
    for d in (0,5,8,11):
        maxL=max(d+1+sum(n*max(x[0] for x in local[ab]) for n,ab in zip(sh,types+((2,2),))) for sh in shapes(d,r))
        minU=min(sum(n*min(x[1] for x in local[ab]) for n,ab in zip(sh,types+((2,2),))) for sh in shapes(d,r))
        assert maxL<=r+d//2+d+1 and minU>=3*r-3*d//2
        print("r,d",r,d,"all-profile envelope maxL,minU",maxL,minU,"target",2*r+1)

# Hard rank r=10. Project off t full axes and omit their 4t terms.
# Remaining N'=4(10-t)+1 terms have an odd zero in a kernel-supported layer.
# For that profile, try all possible behaviors of the t omitted rows.
# No vector matrix is sampled: an empty bad set excludes the whole shape.
@lru_cache(None)
def bad(sh,d,t):
    short=sh[:-1]+(sh[-1]-t,)
    layers=odd_layers(10-t)
    result=set()
    for L,U,p in states(short):
        for H in range(d+2):
            l,u=L+H,U+H
            if not any(l<=j<=u and (p or (j-l)%2==0) for j in layers): continue
            # q omitted full rows see nonzero residues, t-q see zero.
            for q in range(t+1):
                a,b=l+q,u+4*t-q
                if not (a<=21<=b and (p or q or (21-a)%2==0)):
                    result.add(H)
                    break
    return tuple(sorted(result))

print("kernel-supported odd lengths",[(s,odd_layers(s)) for s in range(11)])
for d in range(12):
    unresolved=[]
    cover=Counter()
    for sh in shapes(d,10):
        opts=[bad(sh,d,t) for t in range(sh[-1]+1)]
        shortest=min(opts,key=len)
        if shortest: unresolved.append((sh,shortest))
        else: cover[opts.index(())]+=1
    print("r10 defect",d,"universally excluded",sum(cover.values()),"by projection",dict(cover),
          "still open",len(unresolved))
    if unresolved:
        print("  unresolved H signatures",dict(Counter(opt for sh,opt in unresolved)))
        print("  example shape in order 00,10,11,20,21,22:",unresolved[0])
```

