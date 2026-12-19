```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from time import monotonic

degrees = [(6,6,6), (8,6,4), (9,8,6), (11,7,5)]

@lru_cache(None)
def triples(n):
    return tuple((i,j,n-i-j) for i in range(n+1) for j in range(n-i+1))

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

@lru_cache(None)
def states(d):
    ans = []
    for k in range(4,sum(d)-3,5):
        for u in triples(k):
            e = sub(d,u)
            if min(e)<0:
                continue
            for t in range(1,sum(e)-2,5):
                for a in triples(t):
                    b = sub(e,a)
                    if min(b)>=0 and sum(b)%5==3:
                        ans.append((a,b,u))
    return tuple(ans)

def system(d):
    src = states(d)
    base = sorted(s for s in src if sum(s[2])==4)
    ix = {s:i for i,s in enumerate(base)}
    rep = {}
    for s in src:
        a,b,u = s
        if s in ix:
            rep[s] = ((ix[s],1,4),)
        else:
            v = next(v for v in triples(4) if min(sub(u,v))>=0)
            h = sub(u,v)
            rep[s] = ((ix[add(a,h),b,v],-1,-sum(a)),
                      (ix[a,add(b,h),v],-1,-sum(b)))
    rows = []
    for k in range(5,sum(d)-7,5):
        for delta in triples(k):
            e = sub(d,delta)
            if min(e)<0:
                continue
            for a,b,u in states(e):
                rows.append(((rep[add(a,delta),b,u],sum(a)),
                             (rep[a,add(b,delta),u],sum(b)),
                             (rep[a,b,add(u,delta)],sum(u))))
    return len(base), Counter(sum(s[2]) for s in src), rows

def specialize(rows,q):
    unique = {}
    for i,parents in enumerate(rows):
        v = {}
        for expr,h in parents:
            w = 1+q*h
            for j,c,t in expr:
                v[j] = v.get(j,0)+w*(c+q*t)
        key = tuple(sorted((j,x) for j,x in v.items() if x))
        if key:
            unique.setdefault(key,i)
    return sorted(unique, key=lambda a:(len(a),a[-1][0],a)), unique

def echelon(rows,p):
    piv = {}
    determinant = 1
    for tup in rows:
        v = {j:x%p for j,x in tup if x%p}
        while v:
            k = max(v)
            a = v.pop(k)
            if k not in piv:
                inv = pow(a,-1,p)
                piv[k] = tuple((j,(x*inv)%p) for j,x in v.items())
                determinant = determinant*a%p
                break
            for j,x in piv[k]:
                b = (v.get(j,0)-a*x)%p
                if b:
                    v[j] = b
                else:
                    v.pop(j,None)
    return piv,determinant

def verify_classical(rows,n,p,piv):
    free = sorted(set(range(n))-piv.keys())
    if not free:
        return 0
    H = np.zeros((n,len(free)),dtype=np.int64)
    H[free,np.arange(len(free))] = 1
    for k,row in sorted(piv.items()):
        if row:
            js,xs = zip(*row)
            H[k] = -(np.asarray(xs,dtype=np.int64) @ H[list(js)])%p
    H[H>p//2] -= p
    idx,vals,ptr = [],[],[0]
    for row in rows:
        for j,x in row:
            idx.append(j)
            vals.append(x)
        ptr.append(len(idx))
    A = csr_matrix((vals,idx,ptr),shape=(len(rows),n),dtype=np.int64)
    return int(np.all(A@H==0,axis=0).sum())

for d in degrees:
    start = monotonic()
    n,layers,stack = system(d)
    print("degree",d,"source layers",sorted(layers.items()),"base",n,
          "all scalar recurrences",len(stack),flush=True)
    for q,p in [(0,1000003),(7,1009)]:
        rows,labels = specialize(stack,q)
        piv,det = echelon(rows,p)
        print(" q",q,"prime",p,"distinct nonzero rows",len(rows),
              "rank",len(piv),"nullity",n-len(piv),"pivot minor",det,
              "seconds",round(monotonic()-start,1),flush=True)
        if q==0:
            ok = verify_classical(rows,n,p,piv)
            print(" independent integer kernel columns verified:",ok,
                  "of",n-len(piv),flush=True)
```
