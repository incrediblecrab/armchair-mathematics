```python
from fractions import Fraction as Q
from collections import Counter
import numpy as np
from scipy.optimize import minimize

# Enumerate a superset of the tie-free sorted positive-weight thresholds.
# A mask lists the +1 bits, with bit n-1 the heaviest. Replacing a mask by
# one with larger suffix counts cannot decrease its threshold value.
def games(n):
    N = 1 << n
    all_masks = (1 << N) - 1
    ranks = [tuple((a >> i).bit_count() for i in range(n)) for a in range(N)]
    up = [sum(1 << b for b in range(N) if all(x <= y for x,y in zip(r,ranks[b])))
          for r in ranks]
    down = [sum(1 << b for b in range(N) if up[b] >> a & 1) for a in range(N)]
    dual = [N-1-a for a in range(N)]
    forced = sum(1 << a for a in range(N) if up[dual[a]] >> a & 1)
    lost = sum(1 << dual[a] for a in range(N) if forced >> a & 1)
    def visit(win,lose):
        todo = all_masks ^ (win | lose)
        if not todo:
            yield win
            return
        a = (todo & -todo).bit_length()-1
        for b in (a,dual[a]):
            w,l = win | up[b], lose | down[dual[b]]
            if not w & l:
                yield from visit(w,l)
    yield from visit(forced,lost)

def test(win,n):
    N = 1 << n
    h = np.frombuffer(win.to_bytes((N+7)//8,'little'),dtype=np.uint8)
    f = 2*np.unpackbits(h,bitorder="little")[:N].astype(np.int32)-1
    for i in range(n):
        k = 1 << i
        t = f.reshape(-1,2*k)
        x,y = t[:,:k].copy(),t[:,k:].copy()
        t[:,:k],t[:,k:] = x+y,x-y
    v0 = [-int(f[1<<i]) for i in range(n)]
    assert min(v0)>=0
    idx = [i for i in range(n) if v0[i]]
    v = [v0[i] for i in idx]
    active = sum(1<<i for i in idx)
    if f[active]:
        assert sum(x*x for x in v) <= N*N
        return "single support",None
    top = []
    for s in sorted(map(int,np.flatnonzero(f)),key=int.bit_count,reverse=True):
        assert s & active == s
        if not any(s&t==s for t in top):
            top.append(s)
    rows = [[(s>>i)&1 for i in idx] for s in top]
    def cert(p):
        tot = sum(p)
        q = [sum(a*b for a,b in zip(col,p)) for col in zip(*rows)]
        return min(q)>0 and sum(Q(x*x*tot,z) for x,z in zip(v,q))<=N*N
    if cert([1]*len(rows)):
        return "uniform maximal supports",None
    A = np.array(rows,dtype=float)
    b = np.array(v)/N
    g = lambda p: np.maximum(p@A,1e-12)
    z = minimize(lambda p: sum(b*b/g(p)),np.ones(len(A))/len(A),
                 jac=lambda p: -A@(b/g(p))**2,method='SLSQP',
                 bounds=[(0,1)]*len(A),constraints=[dict(type='eq',fun=lambda p:p.sum()-1)],
                 options=dict(ftol=1e-12,maxiter=300))
    if cert([round(1000000*t) for t in z.x]):
        return "rational convex combination",None
    return "unresolved",(win,idx,v,top,z.fun)

for n in range(1,9):
    c = Counter()
    residual = []
    for w in games(n):
        label,data = test(w,n)
        c[label] += 1
        if data and len(residual)<3: residual.append(data)
    print(n,dict(c),"unresolved examples",residual,flush=True)
```
