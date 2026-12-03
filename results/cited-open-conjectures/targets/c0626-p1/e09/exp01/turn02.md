```python
from pathlib import Path
import sys, pickle
work = Path("/tmp/cap11_17x73vkc")
sys.path.insert(0,str(work))
from core import *

def opens(d):
    return pickle.loads((work/f"d{d}.pkl").read_bytes())["open"]

# Classify quotient profiles for codimension at most two under GL.
def qprofiles(qd):
    add,neg,digs = geom(qd)
    Q = len(neg)
    aut = []
    for cols in it.product(range(Q),repeat=qd):
        im = np.zeros(Q,dtype=int)
        for i,c in enumerate(cols):
            im = add[im,np.choose(digs[:,i],[0,c,neg[c]])]
        if len(set(im)) == Q:
            aut.append(im)
    def comps(n,k):
        if k==1:
            yield (n,)
        else:
            for i in range(n+1):
                for v in comps(n-i,k-1):
                    yield (i,)+v
    done = set()
    prof = []
    for v in comps(11,Q):
        if v in done:
            continue
        a = np.array(v)
        orb = {tuple(a[f]) for f in aut}
        done.update(orb)
        prof.append((v,len(orb)))
    assert len(done)==math.comb(10+Q,Q-1)
    return prof

def qbounds(v,qd):
    add,neg,_ = geom(qd)
    Q=len(neg)
    # M[j,z] lower-bounds the number of distinct sums in the z fiber.
    M=np.zeros((12,Q),np.int16)
    M[0,0]=1
    used=0
    for z,m in enumerate(v):
        if not m: continue
        old=M.copy()
        for t in range(1,m+1):
            b = max(m-t+1,t+1) if t<m else 1
            r = (0,z,neg[z])[t%3]
            V=old[:used+1,add[neg[r]]]
            sl=M[t:t+used+1]
            np.maximum(sl,np.where(V,np.maximum(b,V),0),out=sl)
        used+=m
    hq=0
    for z,m in enumerate(v):
        hq=int(add[hq,(0,z,neg[z])[m%3]])
    assert np.count_nonzero(M[11])==1 and M[11,hq]==1
    return M,hq

for d in (3,4,5,6,7):
    H=3**d
    Ulist=opens(d)
    Rlist=[layers(U+U,d,18)>0 for U in Ulist]
    holes=np.array([H-R.sum(axis=1) for R in Rlist])
    reach=np.array([np.where(row[14:3:-1]>0)[0][0]+1 if np.any(row[14:3:-1]>0) else 12 for row in holes])
    print("d =",d,"first potentially missing layer by singleton size j>=1:",
          sorted(Counter(map(int,reach)).items()),flush=True)
    print("holes for R[4..15] min/max:",holes[:,4:16].min(axis=0).tolist(),
          holes[:,4:16].max(axis=0).tolist(),flush=True)
    if d in (5,6):
        qd=7-d
        prof=qprofiles(qd)
        blocks=[qbounds(v,qd) for v,_ in prof]
        hq=np.array([z for M,z in blocks])
        B=np.array([M[:,0] for M,z in blocks])
        sizes=np.array([s for v,s in prof])
        ok=(B[None,:,:]<=holes[:,None,15:3:-1]).all(axis=2)
        todo=[(i,prof[j][0]) for i,j in zip(*ok.nonzero())]
        (work/f"profile{d}.pkl").write_bytes(pickle.dumps(todo))
        print("profiles",len(prof),"unreduced",sum(sizes),"surviving core/profile orbits",len(todo),
              "unreduced",int((ok*sizes).sum()),"by hq=0/nonzero",
              int(ok[:,hq==0].sum()),int(ok[:,hq!=0].sum()),
              "surviving cores",int(ok.any(axis=1).sum()),flush=True)
    if d==7:
        add,neg,_=geom(7)
        for i,(U,R) in enumerate(zip(Ulist,Rlist)):
            hs=np.flatnonzero(~R[14])
            capsingle=np.ones(H,bool)
            for x,y in it.combinations(set(U),2):
                capsingle[neg[add[x,y]]]=False
            if len(set(U))<len(U):
                # Using an odd singleton on another doubled point creates
                # a second zero triple in addition to the quadruple.
                for x,m in Counter(U).items():
                    if m==1: capsingle[x]=False
            valid=0
            stats=[]
            for h in hs:
                A=[~(R[15-j,neg]|R[14-j,add[h,neg]]) for j in range(6)]
                A[1]&=capsingle
                if all(A[j].sum()>=(1 if j==0 else max(12-j,j+1)) for j in range(6)):
                    valid+=1
                    stats.append(tuple(int(a.sum()) for a in A[1:]))
            print("core",i,U,"h",len(hs),"cardinality-pass",valid,
                  "A1..A5 min/max",(np.min(stats,axis=0).tolist(),np.max(stats,axis=0).tolist()) if stats else "-",flush=True)
```
