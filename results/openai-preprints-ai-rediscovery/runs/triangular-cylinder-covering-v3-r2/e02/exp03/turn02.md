```python
import numpy as np
from itertools import combinations

# Test both the affine-orbit relaxation and a possible uniform certificate:
# for EACH score cell C, is min_v p_C(v)/p_Delta(v) >= (|C|+|C intersect O|)/(3|Delta|)?
# If so, summing eliminates all affine parameters and score parameters simultaneously.
rng = np.random.default_rng(41309)
S = np.array([1., 1., -1., -1.])
P, Q = np.array(list(combinations(range(6), 2))).T
tri = np.array(list(combinations(range(6), 3)))
i, j, k = tri.T

def cell_data(h1, h2):
    B = len(h1)
    H = np.concatenate((np.broadcast_to(np.eye(4), (B,4,4)),
                        h1[:,None,:], h2[:,None,:]), axis=1)
    H /= np.maximum(1e-100, np.max(abs(H), axis=2, keepdims=True))
    N = H[:,:,1:] - H[:,:,:1]
    h = H[:,:,0]
    def dot(a,b):
        return np.einsum('...d,...d->...', a,b)
    c = np.cross(N[:,j],N[:,k])
    det = dot(N[:,i],c)
    ok = abs(det) > 1e-13
    x = -(h[:,i,None]*c + h[:,j,None]*np.cross(N[:,k],N[:,i])
          + h[:,k,None]*np.cross(N[:,i],N[:,j])) / np.where(ok,det,1.)[:,:,None]
    ok &= np.min(np.einsum('btd,bfd->btf',x,N) + h[:,None,:],axis=2) >= -1e-11
    b = np.zeros((B,6))
    for f in range(6):
        choose = np.any(tri == f,axis=1)
        good = ok[:,choose]
        X = x[:,choose,:]
        avg = np.sum(X*good[:,:,None],axis=1)/np.maximum(1,good.sum(axis=1))[:,None]
        X = X-avg[:,None,:]
        n = N[:,f]
        s = np.cross(n,np.eye(3)[np.argmin(abs(n),axis=1)])
        t = np.cross(n,s)
        order = np.argsort(np.where(good,np.arctan2(dot(X,t[:,None,:]),dot(X,s[:,None,:])),4.),axis=1)
        Y = np.take_along_axis(X,order[:,:,None],axis=1)
        Y = np.where(np.take_along_axis(good,order,axis=1)[:,:,None],Y,Y[:,:1,:])
        b[:,f] = abs(dot(np.sum(np.cross(Y,np.roll(Y,-1,axis=1)),axis=1),n))/np.maximum(1e-100,dot(n,n))
    v = np.cross(N[:,P],N[:,Q])
    d = np.concatenate((-v.sum(axis=2,keepdims=True),v),axis=2)
    tv = np.maximum(0,d).sum(axis=2)
    w = np.einsum('bf,bfr->br',b,np.maximum(0,np.einsum('bfd,brd->bfr',N,v)))
    r = np.where(tv>1e-13,w/np.maximum(tv,1e-100),np.inf)
    arg = np.argmin(r,axis=1)
    return r[np.arange(B),arg], np.sum(b*h,axis=1), d[np.arange(B),arg]

def halfspace_fraction(H):
    # Volume fraction of the barycentric halfspace H.lambda >= 0.
    z = np.sort(H,axis=-1).reshape(-1,4)
    cnt = (z>0).sum(axis=1)
    out = (cnt==4).astype(float)
    one = z[cnt==1]
    out[cnt==1] = np.prod(one[:,3:]/(one[:,3:]-one[:,:3]),axis=1)
    three = z[cnt==3]
    out[cnt==3] = 1-np.prod(-three[:,:1]/(three[:,1:]-three[:,:1]),axis=1)
    c,d,a,b = z[cnt==2].T
    c,d = -c,-d
    out[cnt==2] = ((a*b)**2+a*b*(a+b)*(c+d)+(a*a+a*b+b*b)*c*d)/((a+c)*(a+d)*(b+c)*(b+d))
    return out.reshape(H.shape[:-1])

best = slackbest = (np.inf,)
hist = np.zeros(3,dtype=int)
viol = np.zeros(3,dtype=int)
for batch in range(150):
    B = 240
    # Mix broad independent scores, near-constant scores, and scores near one
    # of the two incumbents (a near-duplicate score can still cut a large cell).
    L = rng.uniform(-1,1,(B,4))*10**rng.uniform(-2.2,2.2,(B,1))
    if batch%3==1:
        L += rng.uniform(-2,2,(B,1))
    if batch%3==2:
        L += S*rng.choice([-1,1],(B,1))
    A = np.broadcast_to(S,L.shape)
    C = [cell_data(A,A-L),cell_data(-A,-A-L),cell_data(L-A,L+A)]
    r,V = (np.stack([c[idx] for c in C],axis=1) for idx in [0,1])
    assert np.max(abs(V.sum(axis=1)-1)) < 1e-7
    # Corner tetrahedron at vertex i is (e_i+Delta)/2. S is sign-definite
    # there, so only ONE comparison with L is needed for its volume split.
    g = (S[:,None]*S[None,:])[None,:,:] - L[:,None,:]
    corners = halfspace_fraction(g + np.diagonal(g,axis1=1,axis2=2)[:,:,None])
    vplus,vminus = corners[:,:2].sum(axis=1)/8,corners[:,2:].sum(axis=1)/8
    weighted = 2*V - np.stack((vplus,vminus,0.5-vplus-vminus),axis=1)
    slack = r-weighted/3
    live = V.min(axis=1)>1e-7
    if live.any():
        row = np.argmin(np.where(live,r.sum(axis=1),np.inf))
        res = (r[row].sum(),L[row].tolist(),r[row].tolist(),V[row].tolist())
        if res[0]<best[0]: best=res
        idx,f = np.unravel_index(np.argmin(np.where(live[:,None],slack,np.inf)),slack.shape)
        res = (slack[idx,f],int(f),L[idx].tolist(),r[idx].tolist(),(weighted[idx]/3).tolist(),C[f][2][idx].tolist())
        if res[0]<slackbest[0]: slackbest=res
    viol += ((slack < -1e-8)&live[:,None]).sum(axis=0)
    hist += [live.sum(), ((r.sum(axis=1)<.5-1e-8)&live).sum(), ((r.sum(axis=1)<.50001)&live).sum()]
print("live partitions, relaxed sum below .5, below .50001:",hist)
print("lowest sum / scores / per-cell ratios / volumes:",best)
print("per-cell density failures (+,-,third):",viol)
print("lowest cell slack / cell / scores / ratios / required / direction:",slackbest)
```
