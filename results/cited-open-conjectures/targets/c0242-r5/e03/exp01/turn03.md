```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from sympy import primerange

n, h = 8197, 4098
ends = sorted(n-int(p) for p in primerange(4099, n+1))
b = [1]
for k in range(h):
    b.append(-b[-1]*(n-k)//(k+1))
assert all(x % 4099 == 1 for x in b) and sum(b) == comb(8196,4098)

# Join entire sets of surviving prefixes to the next strip. Digits encode
# a in {-1,0,1}; stored prefixes encode d=a-c, zero before position s.
W = 24
MAXSIDE, MAXQUERY, MAXHITS = 1_650_000, 3_300_000, 90000
start = monotonic()
status = {c: {} for c in (0,1)}
depths = Counter()
exact = []
peak = (0,None)
longest = (0,None)
cuts = []

def values(U,V,p):
    x = np.zeros(1,np.int32)
    y = x.copy()
    for u,v in zip(U,V):
        x = np.concatenate(((x-u)%p,x,(x+u)%p))
        y = np.concatenate(((y-v)%p,y,(y+v)%p))
    return x,y

def digits(ids,m,c):
    out = np.empty((len(ids),m),np.int8)
    for i in range(m):
        out[:,i] = (ids%3).astype(np.int8)-1-c
        ids = ids//3
    return out

class Budget(Exception): pass

def join(words,s,old,r,c):
    p = n-r
    L = len(words)
    w = r-old
    splits = [(max(3**(w-a), L*3**a),a)
              for a in range(w+1)
              if 3**(w-a)<=MAXSIDE and L*3**a<=MAXQUERY]
    if not splits: raise Budget("join size")
    _,a = min(splits)
    oldlen = old-s+1
    U = np.array([b[k]%p for k in range(s,r+1)],dtype=np.int32)
    V = np.array([int(u)*(n-2*k)**2%p for k,u in zip(range(s,r+1),U)],
                 dtype=np.int32)
    X,Y = values(U[oldlen:oldlen+a],V[oldlen:oldlen+a],p)
    A,B = values(U[oldlen+a:],V[oldlen+a:],p)
    keys = A*p+B
    perm = np.argsort(keys)
    keys = keys[perm]
    del A,B
    # int64 dot products of prefix digits with the new strip coefficients.
    tx = (c*int(U[oldlen:].sum())-words@U[:oldlen].astype(np.int64))%p
    ty = (c*int(V[oldlen:].sum())-words@V[:oldlen].astype(np.int64))%p
    pieces, nhits = [],0
    batch = max(1,180000//len(X))
    for beg in range(0,L,batch):
        end = min(beg+batch,L)
        want = (((tx[beg:end,None].astype(np.int32)-X)%p)*p+
                 (ty[beg:end,None].astype(np.int32)-Y)%p).ravel()
        lo = keys.searchsorted(want,"left")
        hi = keys.searchsorted(want,"right")
        ii = np.flatnonzero(hi>lo)
        if not len(ii): continue
        cnt = hi[ii]-lo[ii]
        count = int(cnt.sum())
        nhits += count
        if nhits>MAXHITS: raise Budget("output size")
        idx = np.repeat(ii,cnt)
        right = perm[np.repeat(lo[ii]-np.cumsum(cnt)+cnt,cnt)+np.arange(count)]
        pieces.append(np.column_stack((words[beg+idx//len(X)],
                                      digits(idx%len(X),a,c),digits(right,w-a,c))))
    return np.concatenate(pieces) if pieces else np.empty((0,r-s+1),np.int8)

def mark(c,ts,tag):
    for t in ts:
        assert t not in status[c]
        status[c][t] = tag

for j,g in enumerate(ends):
    first = (ends[j-1] if j else 0)+1
    s = max(first,g-W+1)
    for c in (0,1):
        last = min(g,2049) if c else g
        mark(c,range(last+1,g+1) if last>=first else range(first,g+1),"balance")
        mark(c,range(first,min(last+1,s)),"width cutoff")
        alive = set(range(s,last+1))
        if not alive: continue
        words = np.empty((1,0),np.int8)
        old = s-1
        for q in range(j,len(ends)):
            r = ends[q]
            try:
                if monotonic()-start>258: raise Budget("time")
                new = join(words,s,old,r,c)
            except Budget as e:
                tag = str(e)+" cutoff"
                mark(c,alive,tag)
                cuts.append((c,g,old,r,len(words),len(alive),tag))
                break
            if len(new):
                if q==j:
                    off = np.argmax(new!=0,axis=1)
                    lead = new[np.arange(len(new)),off]
                    keep = (lead>0 if c==0 else lead!=0) & (s+off<=last)
                    new = new[keep]
                # The exact zeroth moment implies sum a=0, including for
                # prefixes with c=1. There are exactly h-r unknown entries.
                if len(new):
                    new = new[np.abs(c*(r+1)+new.sum(axis=1))<=h-r]
            ts = (set((s+np.argmax(new!=0,axis=1)).tolist())
                  if len(new) else set())
            assert ts<=alive
            mark(c,alive-ts,"excluded")
            depths[c,q-j+1] += len(alive-ts)
            if not ts: break
            alive = ts
            if len(new)>peak[0]: peak = (len(new),(c,g,r))
            if q-j+1>longest[0]: longest = (q-j+1,(c,g,r,len(new),sorted(ts)))
            if r==h:
                exact_ts = set()
                for row in new:
                    a = [c]*s+(row.astype(int)+c).tolist()
                    m0 = sum(x*y for x,y in zip(a,b))
                    m2 = sum(x*y*(n-2*k)**2 for k,(x,y) in enumerate(zip(a,b)))
                    if (m0,m2)==(0,0):
                        t = next(k for k in range(1,h+1) if a[k]!=c)
                        exact_ts.add(t)
                        exact.append((c,t,bytes(x+1 for x in a).hex()))
                mark(c,alive-exact_ts,"excluded")
                mark(c,exact_ts,"exact even solution")
                break
            words,old = new,r

for c in (0,1):
    assert set(status[c]) == set(range(1,h+1))
    print("c",c,"t classification",dict(Counter(status[c].values())))
    print("exclusions by number of joined primes",
          sorted((d,v) for (cc,d),v in depths.items() if cc==c and v))
    for tag in sorted(set(status[c].values())):
        if "cutoff" in tag:
            ts = sorted(k for k,v in status[c].items() if v==tag)
            ranges = []
            for t in ts:
                if ranges and ranges[-1][1]==t-1: ranges[-1][1]=t
                else: ranges.append([t,t])
            print(tag,"ranges",ranges)
print("peak and longest surviving joins",peak,longest)
print("blocked joins (c,first end,old,new,prefixes,t count,reason)",cuts[:100])
print("exact even solutions (byte k = a_k+1)",exact[:3],"total",len(exact))
print("seconds",round(monotonic()-start,2))
```
