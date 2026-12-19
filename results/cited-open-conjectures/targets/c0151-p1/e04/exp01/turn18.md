```python
from collections import Counter
import numpy as np
import sympy as S

rng = np.random.default_rng(180315)
v = np.arange(15)
A = ((4 <= (v[:,None]-v)%15) & ((v[:,None]-v)%15 <= 11)).astype(np.int64)
i,j = np.triu_indices(15)
mult = np.where(i==j,1,2)
common = (A[i]*A[j]).T.copy()
stats = {}
survivors = []
worst = {}

def margin(n,p,t,u,a,b):
    # r=a/b. Return (9 times certified unnormalized margin)*den / den.
    d = (u*b**4-a**4)*b*b
    assert d>0
    return 9*max(0,a**3-t*b**3)**2-(9*p-4*n*n)*d, d

def run(label,X):
    s = stats.setdefault(label,Counter())
    n = X.sum(1)
    assert np.all((0<n)&(n<=520))
    deg = X@A
    inc = X*deg
    p = inc.sum(1)
    E = inc+np.roll(inc,-1,1)+np.roll(inc,-2,1)
    F = 4*n[:,None]**2*(4*n[:,None]**2-6*p[:,None]-6*E)+81*E**2
    best = F.max(1)
    min_only = F[np.arange(len(X)),E.argmin(1)]
    c = X@common
    pair = X[:,i]*X[:,j]
    T = (pair*c)@(mult*A[i,j])
    U = (pair*c*c)@mult
    eligible = (T>0)&(9*p>4*n*n)
    s["sample"]+=len(X)
    s["omega=3"]+=int((T>0).sum())
    s["omega=3, high p"]+=int(eligible.sum())
    s["min e fails but another cut passes"]+=int(np.sum(eligible&(min_only<0)&(best>=0)))
    s["all 15 fail"]+=int(np.sum(eligible&(best<0)))
    s["all 15 fail, full support"]+=int(np.sum(eligible&(best<0)&np.all(X>0,axis=1)))
    # All int64 products here are bounded above by 16*520^6 < 2^63.
    h = 3*(inc@A)+n[:,None]*deg
    wh = X*h
    a = (wh*(wh@A)).sum(1)
    b = (wh*h).sum(1)
    for k in np.flatnonzero(eligible):
        N,P,t,u,num,den = map(int,(n[k],p[k],T[k],U[k],a[k],b[k]))
        C,d = margin(N,P,t,u,num,den)
        delta3 = 2*N*N-3*P
        assert delta3>=0
        if C>=0:
            s["shifted moment passes"]+=1
        if C>=delta3*d:
            s["shifted margin >= Turan deficit/3"]+=1
        if C<0 and best[k]<0:
            s["both unresolved"]+=1
            survivors.append(tuple(map(int,X[k])))
        if delta3:
            score = 10**9*C//(3*delta3*d)
            if score < worst.get(label,(10**30,))[0]:
                worst[label] = (score,tuple(map(int,X[k])),int(best[k]))

# Exactly 12 distinct deterministic sampling rules on each nonempty support:
# one uniform, one random with independent integer entries in {1,...,30},
# and ten independent uneven assignments obtained by rounded Dirichlet draws.
for start in range(1,1<<15,512):
    masks = ((np.arange(start,min(start+512,1<<15))[:,None]>>v)&1)
    run("every support",masks)
    run("every support",masks*rng.integers(1,31,size=masks.shape))
    for alpha in (.12,.25,.5,1.,2.)*2:
        z = masks*rng.gamma(alpha,size=masks.shape)
        X = masks + np.rint(480*z/z.sum(1,keepdims=True)).astype(np.int64)
        run("every support",X)

# Independently vary all six shoulders, three centers, and six intervening
# cells near the cut failures. Repeat with exact zeros and with no zeros.
for _ in range(120):
    B = 512
    g = np.exp(rng.normal(size=(B,3))*10**rng.uniform(-3,-.4,(B,1)))
    W = np.zeros((B,15))
    for k,j0 in enumerate((0,5,10)):
        share = rng.uniform(.002,.48,(B,2))
        W[:,(j0-1)%15] = g[:,k]*share[:,0]
        W[:,(j0+1)%15] = g[:,k]*share[:,1]
        W[:,j0] = g[:,k]*(1-share.sum(1))
    W[:,[2,3,7,8,12,13]] = rng.random((B,6))*10**rng.uniform(-4,-.7,(B,1))
    X = np.rint(480*W/W.sum(1,keepdims=True)).astype(np.int64)
    run("near balanced good groups",X)
    run("filled near balanced good groups",np.maximum(X,1))

for label,s in stats.items():
    print(label,dict(s))
    print("minimum floor(10^9 * shifted margin / Turan deficit), weights, actual max F:",worst[label])
print("simultaneously unresolved after all 15 cuts and shifted moments:",len(survivors))
for w in sorted(set(survivors))[:10]:
    keep = [k for k in range(15) if w[k]]
    Q = S.Matrix(A[np.ix_(keep,keep)].tolist())*S.diag(*(w[k] for k in keep))
    roots = Q.charpoly().as_poly().intervals(eps=S.Rational(1,10**18))
    assert all(lo>0 or hi<=0 for (lo,hi),m in roots)
    rl,ru = roots[-1][0]
    N,P,T,U = sum(w),*(int((Q**k).trace()) for k in (2,3,4))
    c0,d0 = margin(N,P,T,U,int(rl.p),int(rl.q))
    c1,d1 = margin(N,P,T,U,int(ru.p),int(ru.q))
    bound=S.Rational(4*N*N,9)
    dl=bound-sum(m*hi**2 for (lo,hi),m in roots if lo>0)
    du=bound-sum(m*lo**2 for (lo,hi),m in roots if lo>0)
    print("refined",w,"true-rho moment margin scaled by 10^9/N²:",
          (10**9*c0//(9*N*N*d0),-((-10**9*c1)//(9*N*N*d1))),
          "spectral margin at same scale:",(S.floor(10**9*dl/N**2),S.ceiling(10**9*du/N**2)))
```
