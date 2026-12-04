```python
from functools import lru_cache
from time import monotonic

# A shape (a,L,H) includes distance j iff a XOR (j in L or d-j in H).
empty = (0, (), ())
full = (1, (), ())
omit1 = (1, (1,), ())
omit2 = (1, (2,), ())
omitlast = (1, (), (0,))

def included(shape, d, h):
    a,L,H = shape
    return 0 < h <= d and bool(a ^ (h in L or d-h in H))

@lru_cache(None)
def options(col,q):
    return tuple((x,tuple(int(x != y) for y in col))
                 for x in range(min(q,max(col)+2)))

class Budget(Exception):
    pass

def pump_witness(k,d,q,shape,limit):
    # The returned d-column base may be padded with arbitrarily many copies
    # of one additional column. Enforce all base/pumped pair constraints.
    allowed = {}
    for edge in (False,True):
        for delta in (0,1):
            hs = {h for h in range(1,d+1)
                  if all(included(shape,d+n,h+n*delta)==edge for n in range(d+3))}
            allowed[edge,delta] = [[any(v <= h <= v+r for h in hs)
                                     for v in range(d+1)] for r in range(d+1)]
    # For n>d+2 a moving distance cannot meet any fixed low exception;
    # a fixed distance cannot meet any moving high exception in these shapes.
    assert max(shape[1]+shape[2]+(0,)) <= d

    def search(fixed,budget):
        work = 0
        def extend(cols,p):
            nonlocal work
            n = len(p)
            if n==k:
                return tuple(zip(*cols)),p
            for z in ([fixed[n]] if fixed is not None
                      else range(min(q,max(p)+2))):
                flags = [allowed[j==n-1,int(y!=z)] for j,y in enumerate(p)]
                if any(not f[d][0] for f in flags):
                    continue
                dest = [0]*d
                acc = [0]*n
                def fill(i):
                    nonlocal work
                    work += 1
                    if work>budget:
                        raise Budget
                    if i==d:
                        return extend(tuple(c+(x,) for c,x in zip(cols,dest)),p+(z,))
                    lower = dest[i-1] if i and cols[i]==cols[i-1] else 0
                    rem = d-i-1
                    for x,ds in options(cols[i],q):
                        if x<lower or not all(f[rem][a+b] for f,a,b in zip(flags,acc,ds)):
                            continue
                        dest[i]=x
                        for j,b in enumerate(ds): acc[j]+=b
                        ans=fill(i+1)
                        if ans is not None:
                            return ans
                        for j,b in enumerate(ds): acc[j]-=b
                    return None
                ans=fill(0)
                if ans is not None:
                    return ans
            return None
        return extend(((0,),)*d,(0,))

    patterns = [tuple(i//2 for i in range(k)),tuple((i+1)//2 for i in range(k)),
                tuple(i%2 for i in range(k)),(0,)*k,tuple(i%q for i in range(k))]
    for p in patterns+[None]:
        if p is not None and max(p)>=q: continue
        try:
            ans = search(p,limit if p is None else limit//6)
        except Budget:
            continue
        if ans is not None:
            rows,p = ans
            for j in range(k):
                for i in range(j):
                    h=sum(x!=y for x,y in zip(rows[i],rows[j]))
                    assert h>0
                    assert all(included(shape,d+n,h+n*(p[i]!=p[j]))==(j==i+1)
                               for n in range(2*d+11))
            return ans
    return None

start=monotonic()
for k,q,d,survivors in [
        (5,3,6,(empty,full)),
        (6,3,6,(empty,full,omit1,omit2,omitlast)),
        (6,4,6,(empty,full,omit1)),
        (7,4,6,(empty,full,omit1)),
        (8,4,6,(empty,full,omit1,omit2,omitlast)),
        (8,5,6,(empty,full,omit1))]:
    # The previous exhaustive run supplies the induction base at dimension d-1.
    children=set()
    for a,L,H in survivors:
        for toggle in (False,True):
            children.add((a,L,tuple(sorted(tuple(x+1 for x in H)+((0,) if toggle else ())))))
    bad=sorted(children-set(survivors))
    failures=[]
    print("INDUCTION",k,q,"base dimension",d-1,"children to certify",len(bad),flush=True)
    for shape in bad:
        ans=pump_witness(k,d,q,shape,350000)
        if ans is None:
            failures.append(shape)
        else:
            rows,p=ans
            print("child",shape,"base rows",["".join(map(str,v)) for v in rows],
                  "repeatable column","".join(map(str,p)),flush=True)
    print("uncertified",failures,"elapsed",round(monotonic()-start,2),flush=True)
```
