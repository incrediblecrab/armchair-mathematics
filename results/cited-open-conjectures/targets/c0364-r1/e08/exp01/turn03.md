```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations_with_replacement
from time import monotonic
import numpy as np

def base_cases():
    mus = sorted(tuple(reversed(p)) for p in combinations_with_replacement(range(5), 7)
                 if p[-1] == 4 and sum(p) == 16)
    hist = {p: np.zeros(2187, dtype=np.int64) for p in mus}
    @cache
    def steps(p):
        out = []
        for a,b in combinations_with_replacement(range(7), 2):
            q = list(p)
            q[a] += 1
            q[b] += 1
            if q[0] <= 4 and all(q[j] <= p[j-1] for j in range(1,7)):
                out.append((tuple(q),a,b))
        return out
    def walk(p,a,b,t,z):
        if t == 8:
            if p in hist:
                hist[p][z] += 1
            return
        for q,c,d in steps(p):
            g = 0 if a<c and b<d else 1 if a<d else 2
            walk(q,c,d,t+1,3*z+g)
    walk((2,0,0,0,0,0,0),0,0,1,0)
    out = []
    for mu in mus:
        ar = hist[mu].reshape((3,)*7)
        for j in range(7):
            ar = ar.cumsum(axis=j)
        out.extend((mu,tuple(map(int,g))) for g in np.argwhere(ar == 3))
    assert len(out) == 1170
    return out

def conjugate(p):
    return tuple(sum(t >= j for t in p) for j in range(1,max(p,default=0)+1))

def triple(mu,g,trans):
    l = tuple(sum(g[i:]) for i in range(8))
    n = tuple(x+2 for x in l)
    if trans:
        l,mu,n = map(conjugate,(l,mu,n))
        l += (0,)*(len(n)-len(l))
    return l,tuple(x for x in mu if x),n

@lru_cache(maxsize=24000)
def options(target,p,width,left):
    k = len(p)
    hi = tuple(min(target[j],p[j-1] if j else target[0])-p[j] for j in range(k))
    lo = tuple(max(0,target[j+left]-p[j]) if j+left<k else 0 for j in range(k))
    if any(a>b for a,b in zip(lo,hi)):
        return ()
    L,H = [0]*(k+1),[0]*(k+1)
    for j in reversed(range(k)):
        L[j],H[j] = L[j+1]+lo[j],H[j+1]+hi[j]
    out,x = [],[0]*k
    def add(j,w):
        if j == k:
            out.append((tuple(a+b for a,b in zip(p,x)),
                        tuple(i for i,t in enumerate(x) for _ in range(t))))
            return
        for t in range(max(lo[j],w-H[j+1]),min(hi[j],w-L[j+1])+1):
            x[j] = t
            add(j+1,w-t)
    if L[0] <= width <= H[0]:
        add(0,width)
    return tuple(out)

def lr(l,mu,n,m,witness=False):
    target = tuple(m*x for x in mu)
    h,k = len(n),len(mu)
    widths = [m*(b-a) for a,b in zip(l,n)]
    gaps = [0]+[m*(a-b) for a,b in zip(l,l[1:])]
    # A cell must leave room for every lower skew cell in its column.
    limits = [tuple(k-1-sum(n[s] >= col for s in range(i+1,h))
                    for col in range(l[i]+1,n[i]+1) for _ in range(m))
              for i in range(h)]
    def moves(i,p,top):
        g = gaps[i]
        for q,row in options(target,p,widths[i],h-1-i):
            if (all(a<b for a,b in zip(top,row[g:])) and
                all(x<=u for x,u in zip(row,limits[i]))):
                yield q,row
    @cache
    def count(i,p,top):
        return int(p==target) if i==h else sum(count(i+1,q,row) for q,row in moves(i,p,top))
    p0 = (0,)*k
    val = count(0,p0,())
    words = []
    if witness:
        def collect(i,p,top,path):
            if i==h:
                words.append(path)
            else:
                for q,row in moves(i,p,top):
                    if count(i+1,q,row):
                        collect(i+1,q,row,path+(tuple(v+1 for v in row),))
        collect(0,p0,(),())
        assert len(words)==val
    count.cache_clear()
    return val,words

cases = base_cases()
hist, examples = Counter(), {}
t0 = monotonic()
for i,(mu,g) in enumerate(cases):
    pair = []
    for trans in (False,True):
        T = triple(mu,g,trans)
        b,_ = lr(*T,1)
        assert b == 3,(i,trans,T,b)
        f,_ = lr(*T,2)
        pair.append(f)
        if f not in (5,6):
            print("COUNTEREXAMPLE:",T,"orientation",trans,"base and double",b,f,flush=True)
            print("base tableaux:",lr(*T,1,True)[1],flush=True)
            print("double tableaux:",lr(*T,2,True)[1],flush=True)
            break
    key = tuple(pair)
    hist[key] += 1
    examples.setdefault(key,(i,mu,g))
    if any(x not in (5,6) for x in pair):
        break
    if (i+1)%200==0:
        print("completed",i+1,"seconds",round(monotonic()-t0,1),flush=True)
    if monotonic()-t0 > 250:
        break
print("completed",sum(hist.values()),"of",len(cases),"paired double-stretch counts",sorted(hist.items()))
for key,example in sorted(examples.items()):
    print("first case index, content, gaps:",key,example)
```
