```python
from itertools import combinations_with_replacement
from collections import Counter

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

def compositions(t, n):
    if n == 1:
        yield (t,)
    else:
        for i in range(t+1):
            for v in compositions(t-i, n-1):
                yield (i,)+v

def search(n,K):
    counts = Counter()
    exceptional = {}
    best = None
    for k in range(1,K+1):  # k = a - sum(b), not a
        for h in range(k+1):
            # Sorted leaf types (u_i,v_i). Impose the triangle bound now.
            types = [(u,v) for u in range(k+1) for v in range(k+1)
                     if h+u+v <= 2*k]
            def extend(prefix,start,umax,vmax):
                if len(prefix)==n:
                    if prefix <= tuple(sorted((v,u) for u,v in prefix)):
                        yield prefix
                    return
                for j in range(start,len(types)):
                    u,v = types[j]
                    if u+vmax<=k and v+umax<=k:
                        yield from extend(prefix+((u,v),),j,max(umax,u),max(vmax,v))

            for pairs in extend((),0,0,0):
                counts['edge orbits'] += 1
                u,v = zip(*pairs)
                # Hub constraints require b_o >= m. At most one leaf has
                # u_i+v_i>k, since u_i+v_j and u_j+v_i are both <= k.
                m = max(0,h+sum(u)-k,h+sum(v)-k)
                heavy = max(range(n),key=lambda j:u[j]+v[j])
                l = max(0,u[heavy]+v[heavy]-k)
                others = [j for j in range(n) if j!=heavy]
                def corners():
                    if m>=l:
                        yield (0,)*n+(m,)
                    else:
                        for bo in range(m,l+1):
                            for c in compositions(l-bo,n-1):
                                b=[0]*n
                                for i,x in zip(others,c): b[i]=x
                                yield tuple(b)+(bo,)
                s=(h,)+u+v
                p0=C3(k-1)-sum(map(C3,s))
                v0=k**3-sum(x**3 for x in s)
                for b in corners():
                    # Minimal pair penalties are all on independent vertices:
                    # leaf 0..n-1, then isolate; both hub penalties vanish.
                    counts['minimal corners']+=1
                    e1=e2=e3=0
                    for x in b:
                        e3+=x*e2; e2+=x*e1; e1+=x
                    P=p0+C2(k-1)*e1+(k-1)*e2+e3
                    V=v0+3*k*k*e1+6*k*e2+6*e3
                    for i,(x,y) in enumerate(pairs):
                        P-=b[i]*(C2(x)+C2(y))
                        V-=3*b[i]*(x*x+y*y)
                    assert V>=0
                    if V>0:
                        counts['big']+=1
                        counts['big equality']+=P==0
                        counts['big negative']+=P<0
                        if best is None or P<best: best=P
                    else:
                        counts['nonbig']+=1
                        counts['nonbig negative']+=P<0
                        counts['nonbig without saturated edge']+=max(s)<k
                    if (V>0 and P<0) or (V==0 and max(s)<k):
                        exceptional.setdefault((V>0,max(s)<k),(k,h,pairs,b,P,V))
    print("n,K",n,K,dict(counts),"minimum big P",best,
          "exceptional examples",exceptional,flush=True)

for n,K in [(2,16),(3,9),(4,6),(5,5),(8,3)]:
    search(n,K)
```
