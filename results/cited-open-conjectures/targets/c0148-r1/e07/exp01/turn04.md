```python
import time
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import factorial, prod
import numpy as np

start = time.monotonic()
n, N = 13, 64
primes = (998244353, 1004535809, 469762049)
assert prod(primes) > 2**(n+1)*factorial(n)**2

def partitions(s, cap):
    if s == 0:
        yield ()
    for j in range(1, min(s, cap)+1):
        for u in partitions(s-j, j):
            yield (j,)+u

parts = [list(partitions(s,s)) for s in range(n+1)]
idx = [{v:i for i,v in enumerate(row)} for row in parts]

def pad(u,s):
    return u+(0,)*(s-len(u))

@lru_cache(None)
def cells(v):
    return tuple((w-j-1, sum(x>j for x in v[i+1:]))
                 for i,w in enumerate(v) for j in range(w))

@lru_cache(None)
def DB(v):
    return sum(a for a,l in cells(v)), sum(l+1 for a,l in cells(v))

@lru_cache(None)
def dom(u,v):
    return all(x<=y for x,y in zip(accumulate(pad(u,n)),accumulate(pad(v,n))))

priority = [((5,4,3,1),1), ((7,4,2),2)]
todo = [v for v,m in priority] + [v for v in parts[n]
        if v[0]>2 and len(v)>1 and v[1]>1 and v not in dict(priority)]
assert len(todo)==83 and all(max(DB(v))<N for v in todo)
labels = {v:[u for u in parts[n] if dom(u,v)] for v in todo}
select = {v:np.array([idx[n][u] for u in labels[v]]) for v in todo}

@lru_cache(None)
def vertical(u,s):
    h = pad(u,s)
    return [(i,v) for i,v in enumerate(parts[s])
            if all(0<=b-a<=1 for a,b in zip(h,pad(v,s)))]

@lru_cache(None)
def psi(u,v):
    h = pad(u,len(v))
    rows = {i for i in range(len(v)) if v[i]>h[i]}
    cols = {v[i]-1 for i in rows}
    f = Counter()
    for i,ui in enumerate(u):
        if i not in rows:
            for j in cols:
                if j < ui:
                    for w,sign in ((v,1),(u,-1)):
                        a, l = w[i]-j-1, sum(x>j for x in w[i+1:])
                        f[a,l+1] += sign
                        f[a+1,l] -= sign
    return tuple((ab,k) for ab,k in sorted(f.items()) if k)

steps = []
for s in range(1,n+1):
    row = []
    for i,v in enumerate(parts[s]):
        u = tuple(x-1 for x in v if x>1)
        k = sum(u)
        h = idx[k][u]
        add = [(z,j) for z in range(h+1) for j,_ in vertical(parts[k][z],s)]
        pred = vertical(u,s)
        assert pred[-1]==(i,v) and not psi(u,v) and all(j<=i for z,j in add)
        row.append((k,h,add,[(j,psi(u,w)) for j,w in pred[:-1]]))
    steps.append(row)

def evalchunk(p,ii):
    root = pow(3,(p-1)//N,p)
    assert pow(root,N//2,p)==p-1
    w = np.array([pow(root,i,p) for i in range(N)],dtype=np.int64)
    q,t = np.tile(3*w%p,len(ii)), np.repeat(pow(3,16,p)*w[ii]%p,N)
    qp,tp = [np.ones_like(q)],[np.ones_like(t)]
    for _ in range(n):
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
        y,e = np.ones_like(x),p-2
        while e:
            if e&1:
                y = y*x%p
            x = x*x%p
            e >>= 1
        return y
    @lru_cache(None)
    def weight(spec):
        z = np.ones_like(q)
        for ab,k in spec:
            a = f(ab) if k>0 else inv(ab)
            for _ in range(abs(k)):
                z = z*a%p
        return z

    P = [[np.ones((1,len(q)),dtype=np.int64)]]
    for row in steps:
        current = []
        for i,(k,h,add,sub) in enumerate(row):
            a = np.zeros((i+1,len(q)),dtype=np.int64)
            for z,j in add:
                a[j] += P[k][h][z]
            a %= p
            for j,spec in sub:
                a[:j+1] -= current[j]*weight(spec)%p
            current.append(a%p)
        P.append(current)
    out = {}
    for v in todo:
        spec = tuple(sorted(Counter((a,l+1) for a,l in cells(v)).items()))
        pp = P[n][idx[n][v]]
        assert np.count_nonzero(pp)==np.count_nonzero(pp[select[v]])
        out[v] = (pp[select[v]]*weight(spec)%p).astype(np.int32)
    return out

def idft(a,p,axis):
    root = pow(3,(p-1)//N,p)
    rev = [int(f'{i:06b}'[::-1],2) for i in range(N)]
    x = np.ascontiguousarray(np.moveaxis(a,axis,-1)[...,rev],dtype=np.int64)
    h = 1
    while h<N:
        y = x.reshape(-1,N//(2*h),2*h)
        lo = y[:,:,:h].copy()
        tw = np.array([pow(root,-(j*N//(2*h)),p) for j in range(h)],dtype=np.int64)
        hi = y[:,:,h:]*tw%p
        y[:,:,:h],y[:,:,h:] = (lo+hi)%p,(lo-hi)%p
        h *= 2
    return np.moveaxis(x*pow(N,-1,p)%p,-1,axis)

def recover(p):
    vals = {v:np.empty((len(labels[v]),N,N),dtype=np.int32) for v in todo}
    for lo in range(0,N,2):
        chunk = evalchunk(p,[lo,lo+1])
        for v,x in chunk.items():
            vals[v][:,lo:lo+2] = x.reshape(-1,2,N)
    out = {}
    for v in todo:
        D,B = DB(v)
        x = idft(idft(vals.pop(v),p,-1),p,-2)
        assert not x[:,B+1:].any() and not x[:,:,D+1:].any()
        scales = np.array([[pow(3,-16*b-a,p) for a in range(D+1)]
                           for b in range(B+1)],dtype=np.int64)
        x = x[:,:B+1,:D+1]*scales%p
        diag = np.zeros((B+1,D+1),dtype=np.int64)
        diag[0,0] = 1
        for a,l in cells(v):
            b = l+1
            diag[b:,a:] -= diag[:-b,:D+1-a].copy()
        assert labels[v][-1]==v and np.array_equal(x[-1],diag%p)
        out[v] = x.astype(np.int32)
    return out

res = []
for p in primes:
    res.append(recover(p))
    print("generic modulus",p,"seconds",round(time.monotonic()-start,1),flush=True)

def generic_check(v,c):
    D,B = DB(v)
    assert np.array_equal(c,-c[:,::-1,::-1])
    en = np.zeros((B+1,D+1),dtype=object)
    for u,x in zip(labels[v],c):
        if len(u)==1 or u[1]==1:
            en += (-1)**(n+len(u)-2)*x.astype(object)
    z = np.zeros_like(en)
    z[0,0],z[n,0] = 1,-1
    for i,r in enumerate(v):
        for j in range(r):
            if (i,j)!=(0,0):
                y = np.zeros_like(z)
                y[:,j:] += z[:,:D+1-j]
                y[i:,:] -= z[:B+1-i,:]
                z = y
    assert np.array_equal(en,z),v

p,r,s = primes
exact = {}
for v in todo:
    a,b,c = (z.pop(v).astype(np.int64) for z in res)
    x = a-(a>p//2)*p
    if not (np.array_equal(x%r,b) and np.array_equal(x%s,c)):
        x = a+p*((b-a)%r*pow(p,-1,r)%r)
        x -= (x>p*r//2)*(p*r)
        if not np.array_equal(x%s,c):
            h = ((c-x%s)%s*pow(p*r,-1,s)%s).astype(object)
            x = x.astype(object)+h*(p*r)
            x -= (x>p*r*s//2)*(p*r*s)
    assert all(np.array_equal(x%mod,y) for mod,y in zip(primes,(a,b,c)))
    generic_check(v,x)
    exact[v] = x
print("exact arrays",len(exact),"generic nonzeros",sum(np.count_nonzero(c) for c in exact.values()),
      "max abs",max(int(abs(c).max()) for c in exact.values()),flush=True)

def quotient(v,m):
    c = exact[v]
    D,B = DB(v)
    x = np.zeros((len(c),B*m+D+1),dtype=object)
    for i in range(B+1):
        x[:,i*m:i*m+D+1] += c[:,B-i,:]
    for _ in range(n):
        x = np.cumsum(x,axis=1,dtype=object)
        assert not x[:,-1].any(), (v,m)
        x = x[:,:-1]
    x = -x
    assert np.array_equal(x,x[:,::-1])
    return x

def check_actual(v,m,x):
    if x.min()<0:
        i,d = map(int,np.argwhere(x<0)[0])
        print("ACTUAL NEGATIVE",v,m,labels[v][i],d,x[i,d],
              "generic sparse terms (a,b,integer)",
              [(int(a),int(b),int(exact[v][i,b,a]))
               for b,a in np.argwhere(exact[v][i]!=0)],flush=True)
        raise SystemExit

for v,m in priority:
    x = quotient(v,m)
    check_actual(v,m,x)
    rows = list(np.flatnonzero(np.any(x!=0,axis=1)))
    maximal = [labels[v][i] for i in rows if not any(
               j!=i and dom(labels[v][i],labels[v][j]) for j in rows)]
    print("PRIORITY",v,m,"ideal",len(x),"surviving",len(rows),"positive",
          np.count_nonzero(x),"diagonal",bool(x[-1].any()),"maximal",maximal,flush=True)
    for u in maximal:
        y = x[labels[v].index(u)]
        d = np.flatnonzero(y)
        print("maximal polynomial",u,"start",int(d[0]),"coeffs",
              y[d[0]:d[-1]+1].tolist(),flush=True)

stats = Counter()
def difference(v,kind,x,orders):
    stats[kind+"_entries"] += x.size
    stats[kind+"_positive"] += np.count_nonzero(x>0)
    if x.min()<0:
        bad = np.argwhere(x<0)
        stats[kind+"_negative"] += len(bad)
        if stats[kind+"_negative"]==len(bad):
            a = tuple(map(int,bad[0]))
            print("NEGATIVE DIFFERENCE ONLY",v,kind,orders,labels[v][a[0]],a[1:],
                  int(x[a]),flush=True)

for z,v in enumerate(todo,1):
    D,B = DB(v)
    for m in range(1,D+1):
        x = quotient(v,m)
        check_actual(v,m,x)
        stats["finite_pairs"] += 1
        stats["finite_entries"] += x.size
        stats["finite_positive"] += np.count_nonzero(x)
        stats["finite_survivors"] += np.count_nonzero(np.any(x!=0,axis=1))
    grids = []
    for k in range(n):
        m = D+1+k
        x = quotient(v,m)
        check_actual(v,m,x)
        grid = np.zeros((len(x),(B+1)*m),dtype=object)
        grid[:,:x.shape[1]] = x
        grids.append(grid.reshape(len(x),B+1,m))
    fixed = [g[:,:,:D] for g in grids]
    for order in range(n):
        difference(v,"fixed",fixed[0],order)
        fixed = [y-x for x,y in zip(fixed,fixed[1:])]
    mixed = [[grids[i+j][:,:,D+i] for j in range(n-i)] for i in range(n)]
    for jorder in range(n):
        col = [row[0] for row in mixed]
        for iorder in range(n-jorder):
            difference(v,"mixed",col[0],(iorder,jorder))
            col = [y-x for x,y in zip(col,col[1:])]
        mixed = [[y-x for x,y in zip(row,row[1:])] for row in mixed[:-1]]
    stats["finished_shapes"] += 1
    if z<=2 or z%10==0 or z==len(todo):
        print("completed",z,"seconds",round(time.monotonic()-start,1),dict(stats),flush=True)
```
