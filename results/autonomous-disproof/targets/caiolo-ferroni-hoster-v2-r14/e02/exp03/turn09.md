```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod
from sympy import factorint

# Bound the actual discriminant for arbitrary cores, not the discriminant
# of an average core. Group signed flags with identical rational subflags
# BEFORE applying any density or nonspanning estimates.
W = [[sum((-1)**((u ^ v).bit_count()) for u in us if u & v == v)
      for v in range(16)] for us in ((15,), (14,13,11), (10,))]

@cache
def ordinary(i,j):
    groups = Counter()
    def visit(s,k,l,mask,steps,mult):
        if (k,l) == (i,j):
            dims = tuple(sorted(set(steps)-{0}))
            for z in range(3):
                groups[z,dims] += mult*W[z][mask]
        for r in range(mask.bit_length()+1,5):
            for a,b in product(range(k,i+1),range(l,j+1)):
                t = r-a-b
                if s <= t:
                    visit(t,a,b,mask | (1<<(r-1)),steps+(t,),
                          mult*comb(i-k,a-k)*comb(j-l,b-l))
    visit(0,0,0,0,(),1)
    return [(z,ds,v) for (z,ds),v in groups.items() if v]

@cache
def saturation(i,j):
    groups = Counter()
    def visit(s,k,l,sat,mask,steps,first,mult):
        if sat and l == j:
            for z in range(3):
                v = mult*W[z][mask]
                if v:
                    groups[z,steps,first,v>0] += v
        for t in range(s,5):
            for a,b in product(range(k,i+1),range(l,j+1)):
                for on in ((True,) if sat else (False,True)):
                    if on and (t<3 or k!=i or a!=i):
                        continue
                    r = t+b+(0 if on else a)
                    if mask.bit_length() < r <= 4:
                        visit(t,a,b,on,mask | (1<<(r-1)),steps+(t,),
                              len(steps) if on and not sat else first,
                              mult*comb(i-k,a-k)*comb(j-l,b-l))
    visit(0,0,0,False,0,(),-1,1)
    return groups

def overlap(i,k,I):
    return comb(I,i)*comb(i,i+k-I) if max(i,k)<=I<=i+k else 0
products = {(I,J):[(i,j,k,l,v) for i,j,k,l in product(range(3),repeat=4)
                    if (v:=overlap(i,k,I)*overlap(j,l,J))]
            for I,J in product(range(5),repeat=2)}

def tester(q):
    @cache
    def G(n,k):
        if not 0 <= k <= n:
            return 0
        if k==0 or k==n:
            return 1
        return G(n-1,k-1)+q**k*G(n-1,k)
    ns = [(q**s-1)//(q-1) for s in range(6)]
    N = ns[5]
    cells = ((1,1),(1,0),(0,1),(0,0))
    caps = (1,ns[3]-1,ns[3]-1,N-2*ns[3]+1)

    @cache
    def joint(v,p,b,s):
        # Intersection dimensions of an s-space with fixed p- and
        # b-spaces whose sum is the whole v-space. Choose its intersection
        # with P, its image modulo P, and the graph map over that image.
        c = p+b-v
        dist = Counter()
        for x in range(min(s,p)+1):
            t = s-x
            if t > v-p:
                continue
            for y in range(max(0,x-(p-c)),min(c,x)+1):
                k = p-x-c+y
                ways = (G(c,y)*G(p-c,x-y)*q**((c-y)*(x-y))
                        *G(v-p,t)*q**((c-y)*t))
                for rank in range(min(k,t)+1):
                    dist[x,y+t-rank] += (ways*G(t,rank)
                                          *prod(q**k-q**a for a in range(rank)))
        assert sum(dist.values()) == G(v,s)
        return dist

    @cache
    def layout(ds,i,j):
        s = ds[-1] if ds else 0
        allflags = G(5,s)*prod(G(b,a) for a,b in zip(ds,ds[1:]))
        if 1 not in ds:
            ok = sum(w for (a,b),w in joint(5,3,3,s).items()
                     if a+i<=2 and b+j<=2)
            return (ok*prod(G(b,a) for a,b in zip(ds,ds[1:])),0,0,0,0),allflags
        inside = prod(G(b-1,a-1) for a,b in zip(ds,ds[1:]))
        perpoint = [inside*sum(w for (a,b),w in joint(4,3-u,3-v,s-1).items()
                               if a+u+i<=2 and b+v+j<=2) for u,v in cells]
        return (0,*perpoint),allflags

    @cache
    def satmax(steps,f):
        t = steps[f]
        return (G(2,t-3)*prod(G(b,a) for a,b in zip(steps[:f],steps[1:f+1]))
                *prod(G(5-a,b-a) for a,b in zip(steps[f:],steps[f+1:])))

    fixed, losses = {}, {}
    for i,j,z in product(range(3),repeat=3):
        vec = [0]*5
        losses[i,j,z] = []
        for u,ds,w in ordinary(i,j):
            if u!=z:
                continue
            form,total = layout(ds,i,j)
            for k,v in enumerate(form):
                vec[k] += w*v
            if any(t>=2 for t in ds):
                losses[i,j,z].append((w,ds,total))
        lower = upper = 0
        for k,l in ((i,j),(j,i)):
            for (u,steps,f,pos),w in saturation(k,l).items():
                if u==z:
                    v = w*satmax(steps,f)
                    lower += min(0,v)
                    upper += max(0,v)
        fixed[i,j,z] = vec,lower,upper

    @cache
    def calc(L,H):
        def minimum(vec):
            # Integer linear optimization over the four point classes.
            cost = vec[1:]
            count = max(L,min(H,sum(n for n,v in zip(caps,cost) if v<0)))
            value = vec[0]
            for v,n in sorted(zip(cost,caps)):
                k = min(n,count)
                value += k*v
                count -= k
            assert not count
            return value
        @cache
        def fail(t):
            gap = F(L*ns[t],N)-ns[t-1]
            if gap<=0:
                return F(1)
            var = F(ns[t]*(N-ns[t]),4*(N-1))
            return var/(var+gap**2)
        @cache
        def lost(ds,total):
            bound = sum(fail(t)*(F(ns[t-1],ns[t]) if 1 in ds else 1)
                        for t in ds if t>=2)
            return min(total,(total*bound)//1)
        intervals = {}
        for key,(vec,sl,sh) in fixed.items():
            low = minimum(vec)+sl
            high = -minimum([-v for v in vec])+sh
            for w,ds,total in losses[key]:
                v = w*lost(ds,total)
                low -= max(0,v)
                high -= min(0,v)
            assert low <= high
            intervals[key] = (low,high)
        margins = {}
        for ij,terms in products.items():
            val = 0
            for i,j,k,l,mult in terms:
                b = min(x*y for x in intervals[i,j,1] for y in intervals[k,l,1])
                ac = max(x*y for x in intervals[i,j,0] for y in intervals[k,l,2])
                val += mult*(b-4*ac)
            margins[ij] = val
        return min(margins.values()),margins[0,0]

    def certify(L,H,depth=0):
        v,c = calc(L,H)
        if v>0 or L==H or depth==4:
            return v,c
        mid = (L+H)//2
        a,b = certify(L,mid,depth+1),certify(mid+1,H,depth+1)
        return min(a[0],b[0]),min(a[1],b[1])
    return (certify((2*N+4)//5,(3*N)//5),
            certify(N//2,(N+1)//2))

qs = [q for q in range(2,512) if len(factorint(q))==1]
results = {q:tester(q) for q in qs}
for k,name in enumerate(("[2/5,3/5]","nearest half")):
    failed = [q for q in qs if results[q][k][0]<=0]
    first = next((q for q in qs if q>max(failed,default=1)),512)
    print(name,"certified below 512:",len(qs)-len(failed),"/",len(qs),
          "not certified:",failed)
    print("first prime power beyond last failure:",first,
          "minimum coefficient and constant bounds:",
          results[first][k] if first in results else "use turn 7")
    print("selected exact bounds:",
          [(q,results[q][k]) for q in (7,13,23,47,127,509)])
```
