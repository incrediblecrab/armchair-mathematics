```python
import itertools as it
import math
from collections import defaultdict
from functools import lru_cache
import numpy as np

# Every table here defines the odd, balanced gadget z*h(z*x).
# All noncentral inputs are transitive. By convexity, averaging their
# weights over the symmetry group loses no objective or feasibility.
@lru_cache(None)
def layer(k,s,j):
    return sum((-1)**i * math.comb(s,i)*math.comb(k-s,j-i)
               for i in range(max(0,j-k+s),min(s,j)+1))

def search(r,k,group):
    m = r*k
    den = 1<<m
    def canon(v):
        if group=="sym": return tuple(sorted(v))
        rot = [v[i:]+v[:i] for i in range(r)]
        if group=="dih": rot += [t[::-1] for t in rot]
        return min(rot)
    orb = defaultdict(list)
    for t in it.product(range(k+1),repeat=r):
        orb[canon(t)].append(t)
    keys = sorted(orb)
    p = len(keys)
    assert p<=25
    A = np.array([[sum(math.prod(layer(k,si,ji) for si,ji in zip(s,j))
                       for j in orb[t]) for t in keys] for s in keys],dtype=np.int32)
    degree = np.array(list(map(sum,keys)))
    singleton = next(i for i,d in enumerate(degree) if d==1)
    # First truth value fixed to +1 up to output negation.
    lo = min(13,p-1)
    def partial(cols):
        masks = np.arange(1<<len(cols))
        signs = 1-2*((masks[:,None]>>np.arange(len(cols)))&1)
        return signs.astype(np.int32)@A[:,cols].T
    L = partial(list(range(1,1+lo)))
    H = partial(list(range(1+lo,p))) + A[:,0]
    # At equal (Dodd, Deven, |central coefficient|), only the largest
    # absolute noncentral singleton sum can improve the weighted optimum.
    front = np.full((m+1,m+1,den+1),-1,dtype=np.int32)
    for h in H:
        w = L+h
        do = np.zeros(len(L),dtype=np.int16)
        de = np.zeros_like(do)
        for j in np.argsort(degree):
            if degree[j]:
                dest = do if degree[j]%2 else de
                np.copyto(dest,int(degree[j]),where=w[:,j]!=0)
        np.maximum.at(front,(do,de,np.abs(w[:,0])),m*np.abs(w[:,singleton]))
    best = (-1,None)
    wins = []
    for d,e,a in np.argwhere(front>=0).tolist():
        b = int(front[d,e,a])
        if not b: continue
        if not e:
            assert a==0
            strict = b*b>d*den*den
            score = b/(den*math.sqrt(d))
        elif (e*a)**2 >= max(0,d-e)*b*b:
            # Max of (a*h+b)/sqrt(max(d,e+h^2)) occurs at h=e*a/b.
            strict = e*a*a+b*b>e*den*den
            score = math.sqrt(a*a+b*b/e)/den
        else:
            # Corner h=sqrt(d-e). Compare the surd with exact integers.
            assert d>e
            gap = d*den*den-b*b-a*a*(d-e)
            strict = gap<0 or (2*a*b)**2*(d-e)>gap*gap
            score = (a*math.sqrt(d-e)+b)/(den*math.sqrt(d))
        rec = (a,b,den,d,e)
        if strict: wins.append(rec)
        if score>best[0]: best = (score,rec)
    print(group,r,"blocks of",k,":",1<<(p-1),"tables modulo negation;",
          "best with nonzero noncentral sum",best,"exact wins",wins[:5],flush=True)

for args in [(3,3,"cyc"),(4,2,"cyc"),(7,1,"cyc"),(5,2,"sym"),
             (2,5,"sym"),(3,3,"sym"),(6,1,"cyc"),(4,2,"dih"),
             (3,2,"cyc"),(5,1,"cyc")]:
    search(*args)
```
