```python
from math import comb
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

@cache
def H(m, d):
    if d < 0:
        return 0
    k = d & 1
    return (1 << k) * sum(comb(m-k,j) for j in range(min(m-k,d//2)+1))

@cache
def B(n,p,q):
    return max((H(m,m-p)*H(n-m,n-m-q), m) for m in range(p,n-q+1))

def dp(p,q,a,c,b,trace=False):
    s,t = a-p,b-q
    dtype = np.uint64 if a+b+c <= 63 else object
    def sides(m,h):
        return [np.array([H(m,h+sign*k) for k in range(c+1)],dtype=dtype)
                for sign in (-1,1)]
    A,U = sides(a,s)
    V,W = sides(b,t)
    parents = []
    for i in range(c//2,-1,-1):
        k = c-2*i+1
        g = A[:k,None]*W[None,:k]
        if k>1:
            g += U[:k,None]*V[None,:k]
        g *= comb(c,i)
        if i<c//2:
            h = np.zeros((k,k-2),dtype=dtype)
            for x in range(3):
                np.maximum(h[x:x+k-2,:],f,out=h[x:x+k-2,:])
            h2 = np.zeros((k,k),dtype=dtype)
            for y in range(3):
                np.maximum(h2[:,y:y+k-2],h,out=h2[:,y:y+k-2])
            g += h2
        f = g
        if trace:
            parents.append(f)
    idx = np.unravel_index(f.argmax(), f.shape)
    best = int(f[idx])
    if not trace:
        return best
    D,E = [None]*(c+1),[None]*(c+1)
    x,y = map(int,idx)
    for i,arr in enumerate(reversed(parents)):
        j = c-i
        D[i],D[j],E[i],E[j] = s-x,s+x,t-y,t+y
        if i<c//2:
            nxt = parents[-2-i]
            x,y = max(((u,v) for u in range(max(0,x-2),min(x,nxt.shape[0]-1)+1)
                              for v in range(max(0,y-2),min(y,nxt.shape[1]-1)+1)),
                      key=nxt.__getitem__)
    sz = sum(comb(c,i)*H(a,D[i])*H(b,E[c-i]) for i in range(c+1))
    assert sz==best
    cert = []
    for i,j in combinations_with_replacement(range(c+1),2):
        u,v,w,z = D[i],D[j],E[c-i],E[c-j]
        if min(u,v,w,z)<0:
            continue
        ones = max(0,a-(u+v+1)//2)+max(0,i+j-c)
        zeros = max(0,b-(w+z+1)//2)+max(0,c-i-j)
        assert ones>=p and zeros>=q
        cert.append((i,j,ones,zeros))
    return best,D,E,cert

def test(cases,label):
    stats = Counter()
    mix = close = None
    for p,q,a,c,b in cases:
        n = a+b+c
        v = dp(p,q,a,c,b)
        opt,m = B(n,p,q)
        edge = max(H(a,s:=a-p)*H(b+c,b+c-q),
                   H(a+c,a+c-p)*H(b,b-q))
        assert v>=edge, (p,q,a,c,b,v,edge)
        stats['splits'] += 1
        stats['ties'] += v==opt
        stats['beats_one_side'] += v>edge
        if v>opt:
            print("COUNTEREXAMPLE", (p,q,a,c,b), "Bcount",opt,"winning product m",m,
                  "DP and certificate",dp(p,q,a,c,b,True),flush=True)
            raise SystemExit
        if v>edge:
            key = (Fraction(v-edge,opt),p,q,a,c,b,v,edge,opt)
            if mix is None or key>mix:
                mix = key
            key = (Fraction(v,opt),p,q,a,c,b,v,edge,opt)
            if close is None or key>close:
                close = key
    print(label,dict(stats),flush=True)
    for desc,row in [('largest mixing gain/B',mix),('closest mixer to B',close)]:
        if row:
            ratio,p,q,a,c,b,v,edge,opt = row
            _,D,E,cert = dp(p,q,a,c,b,True)
            print(desc,(p,q,a,c,b),"counts (F,one-side,B)",(v,edge,opt),
                  "D",D,"E",E,flush=True)

print("anchor",dp(4,4,30,9,30),flush=True)

def small():
    for n in (13,16,19,22,25):
        for p in range(2,n//2+1):
            for q in range(p,n-p+1):
                for c in range(1,n-1):
                    for a in range(1,(n-c)//2+1 if p==q else n-c):
                        b=n-c-a
                        if a<p and b<q:
                            continue
                        yield p,q,a,c,b
test(small(),"fixed small n=13,16,19,22,25; all feasible private splits, p<=q")

def focused():
    cases=set()
    for p,q in ((2,2),(2,9),(3,24),(4,4),(4,12),(7,8),(9,17),
                (12,12),(15,32),(24,24),(24,48),(63,64),(64,64),(64,127)):
        for extra in (9,18,31,50,79):
            n=p+q+extra
            _,m=B(n,p,q)
            for c in (3,6,9,14,21,30,41):
                if c>=n-1:
                    continue
                for d in (-4,-1,0,1,2,c//4,c//2,3*c//4,c-2,c-1,c,c+1,c+4):
                    a=m-d
                    b=n-c-a
                    if min(a,b)>=1 and (a>=p or b>=q):
                        cases.add((p,q,a,c,b))
    return sorted(cases)
test(focused(),"near maximizing product splits, up to 41 shared coordinates")
```
