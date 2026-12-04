```python
from itertools import product
from functools import lru_cache
import numpy as np

# Can the upper coloring be sharpened all the way to the best uniform lower
# bound from turn 1, simultaneously for EVERY subdivision of a fixed depth?
def sharp(t, k):
    gap = t+1
    B = k*gap+1
    A = 2*B+gap
    g = 2*k+3
    inf = g+1
    lens = range(1,g+2)
    full = (1 << (B+1))-1
    def allowed(h,c):
        return c <= (h//2)*gap if h%2 else B-c <= (h//2)*gap
    ok = [np.array([allowed(h,c) for c in range(B+1)]) for h in lens]
    path = [0]+[sum(1<<int(c) for c in np.flatnonzero(row)) for row in ok]
    assert path[g] == path[g+1] == full

    squares = [p for p in product(lens,repeat=4)
               if p == min(p,(p[1],p[0],p[3],p[2]),
                           (p[2],p[3],p[0],p[1]),p[::-1])]
    L = np.array(squares,dtype=int).T
    a,b,c,d = L
    step = [[0]*(B+1) for h in range(g+2)]
    transfer = np.empty((B+1,len(squares)),dtype=np.int64)
    for i in range(B+1):
        # Partition the A labels by their two source-membership bits: 11,10,01,00.
        cap = np.array([i,B-i,B-i,gap+i])
        H = np.array([(p,q,r,B-p-q-r) for p,q,r in product(*(range(v+1) for v in cap[:3]))
                      if 0<=B-p-q-r<=cap[3]])
        ox,ov = H[:,0]+H[:,1],H[:,0]+H[:,2]
        for h in lens:
            step[h][i] = sum(1<<int(j) for j in np.unique(ov[ok[h-1][ox]]))
        T = np.zeros((B+1,)*4,dtype=np.int64)
        # Given the two target histograms, all intersection sizes in [lo,hi]
        # occur: independently in each cell the possible sizes form an interval.
        for n,y in enumerate(H):
            lo = np.maximum(0,H+y-cap).sum(axis=1)
            hi = np.minimum(H,y).sum(axis=1)
            masks = (1<<(hi+1))-(1<<lo)
            np.bitwise_or.at(T,(ox[n],ox,ov[n],ov),masks)
        for ax in range(4):
            S = np.moveaxis(T,ax,0)
            T = np.moveaxis(np.stack([np.bitwise_or.reduce(S[row],axis=0) for row in ok]),0,ax)
        transfer[i] = T[tuple(L-1)]

    def bad(h):
        return (h<g)&((h&1)==1)
    @lru_cache(None)
    def square(e,o,s):
        good = ~(bad(a+b+c+d)|bad(e+a+c)|bad(o+a+c)|bad(e+b+d)|bad(o+b+d))
        p = (a+b,c+d,e+a+d,o+a+d,e+c+b,o+c+b)
        def shortest(par):
            return np.minimum.reduce([np.where((h<g)&((h&1)==par),h,inf) for h in p])
        image = np.zeros(len(squares),dtype=np.int64)
        for i in range(B+1):
            if (s>>i)&1:
                image |= transfer[i]
        key = (shortest(0)*(inf+1)+shortest(1))*(full+1)+image
        js = np.flatnonzero(good)
        vals,first = np.unique(key[js],return_index=True)
        ans = []
        for val,j in zip(vals.tolist(),js[first].tolist()):
            u,ss = divmod(val,full+1)
            ee,oo = divmod(u,inf+1)
            ans.append(((ee,oo,ss),squares[j]))
        return ans

    bank = {((h if h%2==0 and h<g else inf),(h if h%2 and h<g else inf),path[h]):(h,)
            for h in lens}
    counts = []
    for layer in range(t):
        nxt = {}
        for (e,o,s),prefix in bank.items():
            for h in lens:
                ee,oo = (o,e) if h%2 else (e,o)
                ee,oo = (ee+h if ee+h<g else inf),(oo+h if oo+h<g else inf)
                ss = 0
                for i in range(B+1):
                    if (s>>i)&1:
                        ss |= step[h][i]
                for st,sq in square(ee,oo,ss):
                    nxt.setdefault(st,prefix+(h,)+sq)
        bank = nxt
        counts.append(len(bank))
    legal = fail = 0
    ex = None
    for (e,o,s),prefix in bank.items():
        for h in lens:
            if bad(e+h) or bad(o+h): continue
            legal += 1
            if not (s&path[h]):
                fail += 1
                cand = prefix+(h,)
                if ex is None or (sum(cand),cand)<(sum(ex),ex):
                    ex = cand
    print("depth",t,"k",k,"palette",(A,B),"states by depth",counts,
          "legal (state,cap) pairs",legal,"failed pairs",fail,"failure example",ex,flush=True)

for t in (2,3):
    for k in (2,3):
        sharp(t,k)
```
