```python
import itertools as I, numpy as np
from collections import Counter

trip = list(I.combinations_with_replacement(range(4),3))
profiles = [(j, ids) for ids in I.product(range(20),repeat=3)
            if ids == min(ids,ids[1:]+ids[:1],ids[2:]+ids[:2]) for j in range(4)]
labels = np.array([[j]+[z for i in ids for z in trip[i]] for j,ids in profiles])
ts = (labels[:,1:].reshape(-1,3,3)<2).sum(axis=2)
def rowext(t,ct):
    return np.max(np.maximum(t,ct[:,None]+np.minimum(2,t))+
                  np.minimum(2,np.roll(t,-1,axis=1)),axis=1)
rhi = rowext(ts,labels[:,0]<2)
rlo = 5-rowext(3-ts,labels[:,0]>=2)

def gate(ix,p,q,deriv=False):
    L = labels[ix]
    x = np.where(L<2,p,np.asarray(q).reshape(-1,1))
    x = np.where(L%2,1-x,x)
    c = x[:,0]
    b = x[:,1:].reshape(-1,3,3)
    u,v = b.prod(axis=2),(1-b).prod(axis=2)
    w,H = 1-u-v,(1-c[:,None])*u-c[:,None]*v
    wn = np.roll(w,-1,axis=1)
    out = c+(H*wn).sum(axis=1)
    if not deriv: return out
    ds = []
    for k in range(3):
        du = b[:,:,(k+1)%3]*b[:,:,(k+2)%3]
        dv = (1-b[:,:,(k+1)%3])*(1-b[:,:,(k+2)%3])
        ds.append(((1-c[:,None])*du+c[:,None]*dv)*wn+
                  np.roll(H,1,axis=1)*(dv-du))
    D = np.column_stack((1-((u+v)*wn).sum(axis=1),np.stack(ds,axis=2).reshape(-1,9)))
    return (abs(D)*(L<2)).sum(axis=1),(abs(D)*(L>=2)).sum(axis=1)

ns = len(labels)
ixall = np.arange(ns)
nodes = np.linspace(0,1,6)
Vinv = np.linalg.inv(np.vander(nodes,6,increasing=True))
counts = Counter()
best = {}
def test(ix,p,q):
    if not len(ix): return
    a,b = gate(ix,p,q,True)
    h = np.sqrt(q*(1-q)/(p*(1-p)))
    Wp = max(3,1/(p*(1-p))-3)
    Wq = np.maximum(3,1/(q*(1-q))-3)
    for name,g in [('variance',h),('variance+fourth',h*np.minimum(1,(Wp/Wq)**.25))]:
        B = b*g
        val = (a+B)/np.sqrt(5)
        wt = np.ones_like(val)
        for low,r in [(True,rhi[ix]),(False,rlo[ix])]:
            s = 5-r
            # Endpoint ratios are included by the limiting maximizing weight.
            den = a*s
            w = np.divide(r*B,den,out=np.full_like(val,1.e12),where=den>1.e-16)
            w = np.minimum(w,1.) if low else np.maximum(w,1.)
            z = (a+B*w)/np.sqrt(np.maximum(r+s*w*w,1.e-50))
            wt = np.where(z>val,w,wt)
            val = np.maximum(z,val)
        counts[name] += np.count_nonzero(val>1+1.e-7)
        k = np.argmax(val)
        if name not in best or val[k]>best[name][0]:
            j = ix[k]
            best[name]=(float(val[k]),p,float(q[k]),profiles[j],
                labels[j].tolist(),int(rlo[j]),int(rhi[j]),float(a[k]),float(b[k]),float(wt[k]))

for p in np.unique(np.r_[np.linspace(.01,.49,49),.5,.001,.005,.025,.075]):
    C = (Vinv @ np.stack([gate(ixall,p,q)-p for q in nodes])).T
    # Degree <=5 in q because the multilinear polynomial has total degree five.
    nz = np.abs(C)>2.e-10
    deg = np.where(nz,np.arange(6),-1).max(axis=1)
    inds=[]; qr=[]
    for d in range(1,6):
        ix = np.flatnonzero(deg==d)
        if not len(ix): continue
        mat = np.zeros((len(ix),d,d))
        if d>1: mat[:,1:,:-1] = np.eye(d-1)
        mat[:,0,:] = -C[ix,:d][:,::-1]/C[ix,d,None]
        rt = np.linalg.eigvals(mat)
        ii,jj = np.where((np.abs(rt.imag)<1.e-8)&(rt.real>1.e-7)&(rt.real<1.-1.e-7))
        inds.extend(ix[ii]); qr.extend(rt.real[ii,jj])
    ix = np.flatnonzero(deg==-1)
    if len(ix):
        samp = np.linspace(.001,.999,31)
        inds.extend(np.repeat(ix,len(samp))); qr.extend(np.tile(samp,len(ix)))
    inds=np.array(inds,dtype=int); qr=np.array(qr)
    ok = np.abs(gate(inds,p,qr)-p)<1.e-8
    test(inds[ok],p,qr[ok])
    counts['stationary samples']+=ok.sum()
print("Testing a *sufficient* inequality against any full-degree pure-p partner")
print(dict(counts))
for key,t in best.items(): print(key,t)
```
