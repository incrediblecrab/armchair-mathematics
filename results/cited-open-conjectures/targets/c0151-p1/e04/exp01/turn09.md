```python
from itertools import islice
from collections import Counter
import numpy as np

v = np.arange(15)
A = ((4 <= (v[:, None]-v)%15) & ((v[:, None]-v)%15 <= 11)).astype(np.int64)
i,j = np.triu_indices(15)
mult = np.where(i == j,1,2)
common = (A[i]*A[j]).T.copy()
stats = {}
worst = {}
unresolved = {}

def bracelets():
    a = [0]*16
    def visit(t,p):
        if t == 16:
            if 15%p == 0:
                x = tuple(a[1:])
                rev = x[::-1]
                if all(x <= rev[k:]+rev[:k] for k in range(15)):
                    yield x
            return
        a[t] = a[t-p]
        yield from visit(t+1,p)
        for z in range(a[t-p]+1,3):
            a[t] = z
            yield from visit(t+1,t)
    yield from visit(1,1)

def check(label,X):
    s = stats.setdefault(label,Counter())
    N = X.sum(1)
    deg = X@A
    inc = X*deg
    P = inc.sum(1)
    pair = X[:,i]*X[:,j]
    c = X@common
    T = (pair*c)@(mult*A[i,j])
    U = (pair*c*c)@mult
    e = (inc+np.roll(inc,-1,1)+np.roll(inc,-2,1)).min(1)
    F = 4*N*N*(4*N*N-6*P-6*e)+81*e*e
    s["tested nonzero"] += int((N>0).sum())
    s["triangle support"] += int((T>0).sum())
    use = (T>0)&(9*P>4*N*N)
    s["triangle and high density"] += int(use.sum())
    if not np.any(use):
        return
    X,N,deg,inc,P,T,U,F = (z[use] for z in (X,N,deg,inc,P,T,U,F))
    # h = (3Q+NI)Q1. The shift cancels the two negative eigenvalues
    # at a balanced tripartite core; no root approximations are needed.
    h = 3*(inc@A)+N[:,None]*deg
    wh = X*h
    u = (wh*(wh@A)).sum(1)
    den = (wh*h).sum(1)
    assert max(map(int,N)) <= 100  # all above matrix operations fit int64
    for k,(n,p,t,z,a,b,f) in enumerate(zip(*(vec.tolist() for vec in (N,P,T,U,u,den,F)))):
        ell = max(0,a**3-t*b**3)
        d = (z*b**4-a**4)*b*b
        assert d>0
        cert = 9*ell**2-(9*p-4*n*n)*d
        deficit = 2*n*n-3*p
        assert deficit >= 0
        if cert >= 0:
            s["shifted Rayleigh certifies (3)"] += 1
        else:
            s["shifted Rayleigh unresolved"] += 1
            if len(unresolved.setdefault(label,[]))<4:
                unresolved[label].append((X[k].tolist(),f))
        if f<0:
            s["all cuts fail"] += 1
            if cert<0:
                s["both unresolved"] += 1
        if deficit:
            ratio = (10**9*cert)//(3*d*deficit)
            if ratio < worst.get(label,(10**30,))[0]:
                worst[label]=(ratio,X[k].tolist(),n,p,t,z,a,b,f)
            if cert >= d*deficit:
                s["certified margin >= 1/3 Turan deficit"] += 1
        else:
            assert cert == 0
            s["Turan equality"] += 1

it=bracelets()
while batch:=list(islice(it,1024)):
    X=np.asarray(batch,dtype=np.int64)
    check("0,1,2",X)
    check("1,2,3",X+1)
    # A wider grid on the same orbit representatives puts considerably
    # more weight on one class; includes interior and boundary supports.
    check("0,1,6",np.array([0,1,6],dtype=np.int64)[X])
    check("1,2,6",np.array([1,2,6],dtype=np.int64)[X])

for k,s in stats.items():
    print(k,dict(s))
    print("minimum floor(10^9 * certified margin / Turan deficit); witness and N,P,T,U,u,v,max F:",worst.get(k))
print("first unresolved witnesses",unresolved)
```
