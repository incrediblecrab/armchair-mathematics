```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from itertools import combinations

rng = np.random.default_rng(515031)
v = np.arange(15)
A = ((4 <= (v[:,None]-v)%15) & ((v[:,None]-v)%15 <= 11)).astype(int)
Ts = [t for t in combinations(range(15),3) if all(A[i,j] for i,j in combinations(t,2))]
assert len(Ts) and not any(all(A[i,j] for i,j in combinations(t,2)) for t in combinations(range(15),4))
records = {}
counts = np.zeros(5, dtype=int)

def evaluate(X):
    global counts
    n = X.sum(1)
    Z = X/n[:,None]
    inc = Z*(Z@A)
    p = inc.sum(1)
    e = (inc+np.roll(inc,-1,1)+np.roll(inc,-2,1)).min(1)
    gap = 2/3-p
    keep = (p>4/9) & (gap>1e-10)
    Z,p,e,gap = (z[keep] for z in (Z,p,e,gap))
    root=np.sqrt(Z)
    ev=np.linalg.eigvalsh(root[:,:,None]*A*root[:,None,:])
    r=ev[:,-1]
    d=(ev[:,:-1]**4).sum(1)
    ell=np.maximum(0,-(ev[:,:-1]**3).sum(1))
    # Divide by the edge-density deficit so that homing in on exact
    # Turan equality cannot by itself improve the search objective.
    mom=(4/9-p+ell**2/d)/gap
    cut=(4*(4-6*p-6*e)+81*e**2)/(24*gap)
    true=(4/9-(np.maximum(ev,0)**2).sum(1))/gap
    tri=np.zeros(len(Z),bool)
    for i,j,k in Ts:
        tri|=(Z[:,i]>0)&(Z[:,j]>0)&(Z[:,k]>0)
    scores=np.full((len(X),4),np.inf)
    scores[keep]=np.column_stack([mom,np.maximum(mom,cut),np.where(cut<0,mom,np.inf),true])
    scores[np.flatnonzero(keep)[~tri]]=np.inf
    counts+=np.array([len(X),np.sum(tri),np.sum(tri&(mom<0)),np.sum(tri&(cut<0)),np.sum(tri&(cut<0)&(mom<0))])
    data=np.column_stack([mom,cut,true,p])
    for h,score in enumerate(scores.T):
        i=score.argmin()
        if score[i]<records.get(h,(np.inf,))[0]:
            j=np.searchsorted(np.flatnonzero(keep),i)
            records[h]=(float(score[i]),X[i].tolist(),data[j].tolist())
    return scores

def project(z):
    z=z/np.maximum(z.sum(1,keepdims=True),1e-200)
    x=np.rint(z*30000).astype(int)
    return x

def fresh(b):
    z=rng.gamma(10**rng.uniform(-1.1,.7,(b,1)),size=(b,15))
    for j in range(0,b,4):
        t=Ts[rng.integers(len(Ts))]
        mass=rng.uniform(.9,1.1,3)
        zz=z[j:j+3].copy()
        for row in zz:
            for a in range(3):
                g=np.flatnonzero((A[:,t].sum(1)==2)&(A[:,t[a]]==0))
                row[g]*=mass[a]/row[g].sum()
            row[A[:,t].sum(1)<2]*=10**rng.uniform(-5,-1)
        z[j:j+len(zz)]=zz
    return project(z)

# Independent evolving populations for moment alone, simultaneous failure,
# and the moment conditional on strict failure of every cut.
for mode in range(3):
    K=64
    W=fresh(2048)
    base=np.array([193,4,0,0,6,163,37,0,0,2,188,8,0,0,1])
    W[0]=project(base[None])[0]
    for g in range(85):
        S=evaluate(W)
        order=S[:,mode].argsort()
        # One copy per distinct score prevents clones from absorbing all elites.
        u=np.unique(np.round(S[order,mode],11),return_index=True)[1]
        elite=order[np.sort(u)[:K]]
        elite=elite[np.isfinite(S[elite,mode])]
        if not len(elite):
            W=fresh(1024)
            W[0]=project(base[None])[0]
            continue
        parents=W[rng.choice(elite,896)].astype(float)
        # Coordinate scaling, support creation/deletion, and mass transfers.
        scale=10**rng.uniform(-2.2,.35,(896,1))
        parents*=np.exp(np.clip(scale*rng.normal(size=parents.shape),-8,8))
        R=rng.random(parents.shape)
        parents+=np.where(R<.06,10**rng.uniform(-.3,3.8,parents.shape),0)
        parents[R>.97]=0
        W=np.vstack([W[elite],project(parents),fresh(128)])
    print("mode",mode,"lowest objective and (moment,cut,true gap ratios,p):",records.get(mode),flush=True)
print("Exploratory counts [evaluations, eligible triangle, moment fails, all cuts fail, both]:",counts.tolist())
print("Best vectors for exact follow-up:",records)
```
