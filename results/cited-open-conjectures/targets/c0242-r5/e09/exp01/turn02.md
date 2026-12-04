```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="fold8211-", dir=".")).resolve()
source = r'''
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from time import monotonic
import numpy as np
from sympy import primerange

N, K = 8211, 4092
B = [1]
for k in range(1, K+1):
    B.append(-B[-1]*(N-k+1)//k)
H = [b*k*(N-k)//(N*(N-1)) for k,b in enumerate(B)]
assert B[1] == -N and H[1] == -1

# High positions 4093..4105 are already zero. Lucas gives the last
# possible active index in 0..K, including for primes below N/2.
by_end = {}
for p in map(int, primerange(101,N+1)):
    r = N % p
    if r < 2:
        continue
    e = min(K, (K//p)*p + r)
    if 33 <= e < K:
        by_end[e] = max(p, by_end.get(e,0))
by_end[K] = 2147483647
ends = sorted(by_end)
assert all(all(k % p > N % p for k in range(e+1,K+1))
           for e,p in by_end.items() if e != K)
assert all(N < p*p for p in by_end.values())

def weights(p,i,j):
    return [(B[k]%p, H[k]%p) for k in range(i,j)]

def sums(cols):
    b = np.zeros(1, dtype=np.int64)
    h = b.copy()
    for x,y in cols:
        b = np.concatenate((b-x,b,b+x))
        h = np.concatenate((h-y,h,h+y))
    return b,h

@lru_cache(maxsize=3)
def right_table(p, end, size):
    b,h = sums(weights(p,end-size+1,end+1))
    v = (b%p)*p + h%p
    ix = np.argsort(v)
    return v[ix],ix

def digits(x,d):
    out = np.empty((len(x),d), dtype=np.int8)
    for k in range(d):
        out[:,k] = (x%3).astype(np.int8)-1
        x = x//3
    return out

def join(a,t,u,e,p,side_cap,state_cap):
    d = e-u
    # Balance the number of left probes with the size of the right table.
    m = min(range(d+1),key=lambda j:max(3**j,len(a)*3**(d-j)))
    l = d-m
    if max(3**m,len(a)*3**l) > side_cap:
        return None
    cols = np.array(weights(p,t,u+1),dtype=np.int64)
    initial = a @ cols
    lb,lh = sums(weights(p,u+1,u+l+1))
    v,ix = right_table(p,e,m)
    out = []
    total = 0
    probes = len(lb)*len(a)
    for s in range(0,probes,100000):
        z = np.arange(s,min(s+100000,probes),dtype=np.int64)
        ai,li = divmod(z,len(lb))
        key = ((-initial[ai,0]-lb[li])%p)*p + (-initial[ai,1]-lh[li])%p
        left = np.searchsorted(v,key)
        right = np.searchsorted(v,key,side="right")
        hits = right-left
        mask = hits != 0
        if not mask.any():
            continue
        hits = hits[mask]
        count = int(hits.sum())
        total += count
        if total > state_cap:
            return None
        pos = np.flatnonzero(mask)
        rep = np.repeat(pos,hits)
        offs = np.arange(count)-np.repeat(np.cumsum(hits)-hits,hits)
        ri = ix[left[rep]+offs]
        out.append(np.column_stack((a[ai[rep]],digits(li[rep],l),digits(ri,m))))
    return np.concatenate(out) if out else np.empty((0,e-t+1),dtype=np.int8)

def solve(t,side_cap=540000,state_cap=30000):
    a = np.ones((1,1),dtype=np.int8)
    u = t
    stages = []
    for e in ends[bisect_left(ends,t):]:
        p = by_end[e]
        nxt = join(a,t,u,e,p,side_cap,state_cap)
        if nxt is None:
            return "deferred",p,stages,(u,len(a),e-u)
        stages.append((p,len(nxt)))
        if not len(nxt):
            return "empty",p,stages,None
        a,u = nxt,e
    exact = []
    for w in a:
        b = sum(int(x)*y for x,y in zip(w,B[t:]))
        h = sum(int(x)*y for x,y in zip(w,H[t:]))
        if b == h == 0:
            exact.append(tuple((k,int(x)) for k,x in enumerate(w,t) if x))
    return ("hit" if exact else "integer"),0,stages,(len(a),exact)
'''
(work/"solver.py").write_text(source)
exec(compile(source,str(work/"solver.py"),"exec"))
print("workspace",work,flush=True)
start = monotonic()
records = []
deferred = []
stagecounts = Counter()
for t in range(33,K+1):
    if monotonic()-start > 235:
        deferred.extend(range(t,K+1))
        print("time checkpoint: first unprocessed",t,flush=True)
        break
    status,p,stages,detail = solve(t)
    if status == "deferred":
        deferred.append(t)
    else:
        stagecounts[status,len(stages)] += 1
        if status != "empty":
            print(t,status,detail,flush=True)
    records.append((t,status,p,stages,detail if status!="hit" else "see output"))
(work/"records.txt").write_text("\n".join(map(repr,records)))
(work/"deferred.txt").write_text(" ".join(map(str,deferred)))
print("excluded by stage count",sorted(stagecounts.items()))
print("deferred",len(deferred),"of",K-32,"first 100",deferred[:100])
print("deferred join examples",[(t,p,ds) for t,s,p,_,ds in records if s=="deferred"][:25])
print("seconds",round(monotonic()-start,1),flush=True)
```
