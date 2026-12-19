```python
from bisect import bisect_right
from functools import lru_cache
from math import isqrt
from time import monotonic
import numpy as np

n, m = 8215, 4107
fixed = set(range(37)) | {1369,1370,2738,2739} | set(range(4093,4108))
I = sorted(set(range(m+1)) - fixed - {2055,2056})

def signed(N, k):
    out = [1]
    for i in range(k):
        out.append(-out[-1]*(N-i)//(i+1))
    return out

B = signed(n,m)
H = [0] + [-x for x in signed(n-2,m-1)]
for dst,src in [(2053,2056),(2054,2055)]:
    B[dst] += B[src]
    H[dst] += H[src]

rows = []
for p in range(n-37,m,-1):
    if all(p%d for d in range(2,isqrt(p)+1)):
        e = bisect_right(I,n-p)
        if e:
            C = np.array([(B[i]%p,H[i]%p) for i in I[:e]],dtype=np.int32)
            rows.append((p,e,C))
ends = [e for p,e,C in rows]

def sums(C):
    a = np.zeros((1,2),dtype=np.int32)
    for c in C:
        a = np.concatenate((a-c,a,a+c))
    return a

def decode(ids,w):
    out = np.empty((len(ids),w),dtype=np.int8)
    for k in range(w):
        out[:,k] = ids%3-1
        ids = ids//3
    return out

@lru_cache(maxsize=4)
def table(j,l):
    p,e,C = rows[j]
    L = sums(C[e-l:e])
    key = L[:,0]%p*p + L[:,1]%p
    order = np.argsort(key,kind="stable").astype(np.int32)
    key = key[order]
    bits = None
    if len(key) >= 243:
        bits = np.zeros((p*p+7)//8,dtype=np.uint8)
        np.bitwise_or.at(bits,key>>3,(1<<(key&7)).astype(np.uint8))
    return key,order,bits

def matches(key,order,bits,q):
    if bits is None:
        h = np.arange(len(q))
    else:
        h = np.flatnonzero((bits[q>>3]>>(q&7))&1)
    if not len(h):
        return h,h
    k = q[h]
    lo = key.searchsorted(k)
    if bits is None:
        hit = key[np.minimum(lo,len(key)-1)] == k
        h,k,lo = h[hit],k[hit],lo[hit]
    cnt = key.searchsorted(k,side="right")-lo
    if not len(cnt):
        return h,h
    if cnt.max() == 1:
        return h,order[lo]
    idx = np.repeat(lo-np.cumsum(cnt)+cnt,cnt) + np.arange(cnt.sum())
    return np.repeat(h,cnt),order[idx]

# Stream the matching assignments directly into the next prime. A memory
# boundary splits a table query, never the set of mathematically valid words.
deadline = monotonic()+250
def solve(t):
    b = I.index(t)
    first = bisect_right(ends,b)
    counts, stages, exact = {}, {}, []
    def visit(S,end,j):
        p,e,C = rows[j]
        if j not in stages:
            g = e-end
            l = min(13,g)
            r = g-l
            k = r//2
            stages[j] = (l,r,3**k,sums(C[end:end+k]),
                         sums(C[end+k:end+r]),table(j,l))
        l,r,base,R0,R1,(key,order,bits) = stages[j]
        K = S @ C[b:end]
        nr = 3**r
        counts.setdefault(j,0)
        for start in range(0,len(S)*nr,131072):
            if monotonic()>deadline:
                raise TimeoutError
            ids = np.arange(start,min(start+131072,len(S)*nr),dtype=np.int64)
            parent,rc = np.divmod(ids,nr)
            hi,lo = np.divmod(rc,base)
            Q = -(K[parent] + R0[lo] + R1[hi])
            h,lc = matches(key,order,bits,Q[:,0]%p*p+Q[:,1]%p)
            if not len(h):
                continue
            counts[j] += len(h)
            T = np.column_stack((S[parent[h]],decode(rc[h],r),decode(lc,l)))
            if e < len(I):
                visit(T,e,j+1)
            else:
                for w in T.tolist():
                    if (sum(x*B[i] for x,i in zip(w,I[b:])) == 0 and
                        sum(x*H[i] for x,i in zip(w,I[b:])) == 0):
                        exact.append([(i,x) for x,i in zip(w,I[b:]) if x])
    visit(np.ones((1,1),dtype=np.int8),b+1,first)
    trace = [(rows[j][0],counts[j]) for j in sorted(counts)]
    return trace,exact

groups = [(223,227),(427,431),(933,937),(1269,1273),(1695,1699),
          (2235,2237),(2437,2441),(2593,2599),(2659,2659),(2835,2839),
          (3069,3071),(3355,3359),(3889,3893)]
deferred = sorted({t for a,z in groups for t in range(a,z+1)}
                  | {806,823,2577,4015,4016})
assert len(deferred)==64

def first_width(t):
    b = I.index(t)
    return ends[bisect_right(ends,b)]-b-1

# Small and medium gaps first; also include the branches deferred at a later join.
todo = sorted((t for t in deferred if t!=2577 and first_width(t)<=29),
              key=lambda t:(first_width(t)>27,t))
done = {}
for t in todo:
    try:
        trace,exact = solve(t)
    except TimeoutError:
        print("time boundary; branch not counted:",t,flush=True)
        break
    print(t,trace,"exact survivors:",exact,flush=True)
    done[t] = trace[-1][0] if trace[-1][1]==0 else 0
print("completed:",len(done),"remaining:",sorted(set(deferred)-done.keys()))
```
