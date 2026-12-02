```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="wilson13-"))
(work / "generic.py").write_text(r'''
import numpy as np
from collections import Counter
from functools import lru_cache
from math import factorial

n = 13
N = 64
primes = (998244353, 1004535809, 469762049)
# 3 is a primitive root for all three primes.
def partitions(s, cap):
    if not s:
        yield ()
    for j in range(1, min(s, cap)+1):
        for v in partitions(s-j, j):
            yield (j,)+v

parts = [list(partitions(s,s)) for s in range(n+1)]
idx = [{v:i for i,v in enumerate(row)} for row in parts]

def cells(v):
    return [(v[i]-j-1, sum(x>j for x in v[i+1:]))
            for i in range(len(v)) for j in range(v[i])]

def DB(v):
    c = cells(v)
    return sum(a for a,l in c), sum(l+1 for a,l in c)

todo = [v for v in parts[n] if v[0]>2 and len(v)>1 and v[1]>1]
priority = [((5,4,3,1),1), ((7,4,2),2)]
assert all(max(DB(v)) < N for v in todo)
assert np.prod(primes, dtype=object) > 2**(n+1)*factorial(n)**2

@lru_cache(None)
def vertical(u, s):
    padded = u+(0,)*(s-len(u))
    return [(i,v) for i,v in enumerate(parts[s])
            if all(a<=b<=a+1 for a,b in zip(padded,v+(0,)*(s-len(v))))]

def psi(u,v):
    # Macdonald's elementary Pieri coefficient: b_v/b_u in C minus R.
    h = u+(0,)*(len(v)-len(u))
    rows = {i for i in range(len(v)) if v[i]>h[i]}
    cols = {v[i]-1 for i in rows}
    f = Counter()
    for i,ui in enumerate(u):
        if i in rows: continue
        for j in cols:
            if j>=ui: continue
            for w,sign in ((v,1),(u,-1)):
                a = w[i]-j-1
                l = sum(x>j for x in w[i+1:])
                f[a,l+1] += sign
                f[a+1,l] -= sign
    return tuple((ab,k) for ab,k in sorted(f.items()) if k)

def prepare():
    rows = []
    for s in range(1,n+1):
        row = []
        for i,v in enumerate(parts[s]):
            r = len(v)
            u = tuple(x-1 for x in v if x>1)
            k = s-r
            h = idx[k][u]
            add = [(z,j) for z in range(h+1) for j,_ in vertical(parts[k][z],s)]
            pred = vertical(u,s)
            assert pred[-1] == (i,v) and not psi(u,v)
            assert all(j<=i for z,j in add)
            sub = [(j,psi(u,w)) for j,w in pred[:-1]]
            row.append((k,h,add,sub))
        rows.append(row)
    return rows

steps = prepare()

def evalchunk(p, tindices):
    root = pow(3,(p-1)//N,p)
    assert pow(root,N//2,p)==p-1
    w = np.array([pow(root,i,p) for i in range(N)],dtype=np.int64)
    q = np.tile(3*w%p,len(tindices))
    t = np.repeat(pow(3,16,p)*w[tindices]%p,N)
    qp,tp = [np.ones_like(q)],[np.ones_like(t)]
    for i in range(n):
        qp.append(qp[-1]*q%p)
        tp.append(tp[-1]*t%p)
    @lru_cache(None)
    def f(ab):
        a,b = ab
        return (1-qp[a]*tp[b])%p
    @lru_cache(None)
    def inv(ab):
        x = f(ab)
        assert np.all(x)
        y = np.ones_like(x)
        e = p-2
        while e:
            if e&1: y = y*x%p
            x = x*x%p
            e >>= 1
        return y
    @lru_cache(None)
    def factor(spec):
        z = np.ones_like(q)
        for ab,k in spec:
            a = f(ab) if k>0 else inv(ab)
            for _ in range(abs(k)):
                z = z*a%p
        return z
    P = [[np.ones((1,len(q)), dtype=np.int64)]]
    for row in steps:
        current = []
        for i,(k,h,add,sub) in enumerate(row):
            a = np.zeros((i+1,len(q)),dtype=np.int64)
            for z,j in add:
                a[j] += P[k][h][z]
            a %= p
            for j,spec in sub:
                a[:j+1] -= current[j]*factor(spec)%p
            current.append(a%p)
        P.append(current)
    out = {}
    for v in todo:
        spec = tuple(sorted(Counter((a,l+1) for a,l in cells(v)).items()))
        out[v] = (P[n][idx[n][v]]*factor(spec)%p).astype(np.int32)
    return out

def inverse_dft(a,p,axis):
    # Radix-two inverse transform, in-place butterflies on a contiguous copy.
    root = pow(3,(p-1)//N,p)
    rev = [int(f'{i:06b}'[::-1],2) for i in range(N)]
    x = np.ascontiguousarray(np.moveaxis(a,axis,-1)[...,rev],dtype=np.int64)
    h = 1
    while h<N:
        y = x.reshape(-1,N//(2*h),2*h)
        lo = y[:,:,:h].copy()
        tw = np.array([pow(root,(-j*N//(2*h))%(p-1),p) for j in range(h)],dtype=np.int64)
        hi = y[:,:,h:]*tw%p
        y[:,:,:h] = (lo+hi)%p
        y[:,:,h:] = (lo-hi)%p
        h *= 2
    return np.moveaxis(x*pow(N,-1,p)%p,-1,axis)

def recover(p,chunk=2):
    vals = {v:np.empty((idx[n][v]+1,N,N),dtype=np.int32) for v in todo}
    for lo in range(0,N,chunk):
        ii = list(range(lo,min(lo+chunk,N)))
        block = evalchunk(p,ii)
        for v,x in block.items():
            vals[v][:,lo:lo+len(ii)] = x.reshape(-1,len(ii),N)
    answer = {}
    for v in todo:
        x = inverse_dft(inverse_dft(vals.pop(v),p,-1),p,-2)
        D,B = DB(v)
        assert not np.any(x[:,B+1:]) and not np.any(x[:,:,D+1:])
        x = x[:,:B+1,:D+1]
        scales = np.array([[pow(3,-16*b-a,p) for a in range(D+1)]
                           for b in range(B+1)],dtype=np.int64)
        x = x*scales%p
        diag = np.zeros((B+1,D+1),dtype=np.int64)
        diag[0,0] = 1
        for a,l in cells(v):
            b = l+1
            diag[b:,a:] -= diag[:-b,:D+1-a].copy()
        assert np.array_equal(x[-1],diag%p)
        answer['_'.join(map(str,v))] = x.astype(np.int32)
    return answer
''')
sys.path.insert(0,str(work))
import generic as g, time
start=time.monotonic()
test=g.evalchunk(g.primes[0],[0,1])
print("workspace",work)
print("unresolved",len(g.todo),"priority (D,B)",[g.DB(v) for v,m in g.priority])
print("two-row grid chunk seconds",round(time.monotonic()-start,3),
      "grid outputs",sum(x.size for x in test.values()),flush=True)
```
