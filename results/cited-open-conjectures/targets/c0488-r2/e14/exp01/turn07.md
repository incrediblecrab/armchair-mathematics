```python
from math import comb
from itertools import product
from functools import cache
from collections import Counter

@cache
def ci(ds):
    c = [1]
    for d in ds:
        r = [0]*(len(c)+d-1)
        for i,v in enumerate(c):
            for j in range(d):
                r[i+j] += v
        c = r
    return tuple(c)

@cache
def bound(i,n):
    if i == 0:
        return 100 if n else 0
    total = 0
    rem = n
    for j in range(i,0,-1):
        if not rem:
            break
        a = j
        while comb(a+1,j) <= rem:
            a += 1
        total += comb(a+1,j+1)
        rem -= comb(a,j)
    return total - int(i>=3 and n>0)

def accepts(h,ds):
    p = ci(ds)
    if any(h[len(p):]):
        return False
    h = (h+(0,)*len(p))[:len(p)]
    if not all(0<=a<=v for a,v in zip(h,p)):
        return False
    g = tuple(v-a for v,a in zip(p,h))[::-1]
    return all(b<=bound(k,a) for s in (h,g) for k,(a,b) in enumerate(zip(s,s[1:])))

def sols(h,a,b):
    # Enumerate coordinates of the trace directly. Since h is full below 4,
    # its image modulo the nonzero factor also has the full hypersurface
    # Hilbert function there. Enumerating all values rather than using this
    # fact also handles the zero colon without a special case.
    p = ci((a,4,4))
    q = ci((b,4,4))
    K = max(len(p), a+len(q), len(h))
    h = (h+(0,)*K)[:K]
    p += (0,)*(K-len(p))
    q += (0,)*(K-len(q))
    ranges = []
    for k in range(K):
        lo = h[k]-(q[k-a] if k>=a else 0)
        ranges.append(range(max(0,lo),min(h[k],p[k])+1))
    out = []
    for x in product(*ranges):
        if not accepts(x,(a,4,4)):
            continue
        y = tuple(i-j for i,j in zip(h[a:],x[a:]))+(0,)*a
        if accepts(y,(b,4,4)):
            out.append((x,y))
    return out

for i in [1,2]:
    h=(1,3,6,10,7,7,5,i)
    print("ternary length",sum(h))
    for a,b in [(1,3),(2,2)]:
        f=sols(h,a,b)
        r=sols(h,b,a)
        padded=lambda v:(v+(0,)*12)[:12]
        le=lambda v,w:all(s<=t for s,t in zip(padded(v),padded(w)))
        pairs=sum(le(w,x) and le(y,z) for x,y in f for z,w in r)
        lengths=sum(sum(w)<=sum(x) and sum(y)<=sum(z) for x,y in f for z,w in r)
        print("degrees",a,b,"one-order counts",len(f),len(r),"compatible by length",lengths,
              "compatible degreewise",pairs)
        for name,rows in [("forward",f),("reverse",r)]:
            if rows:
                print(name,"trace lengths",sorted(Counter(sum(x) for x,y in rows).items()))

omega=sorted((t for t in product(range(5),repeat=5) if sum(t)==4 and 4 not in t[1:4]),reverse=True)
print("Omega' size, 17th tuple, weighted value:",len(omega),omega[16],
      sum(x*4**(3-i) for i,x in enumerate(omega[16][:4])))
```
