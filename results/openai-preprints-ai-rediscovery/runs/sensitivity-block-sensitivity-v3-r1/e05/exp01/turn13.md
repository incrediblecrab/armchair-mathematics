```python
import numpy as np
from fractions import Fraction as F
from math import lcm
from scipy.optimize import linprog

def representatives():
    G = [[0]]
    for _ in range(4):
        G = [p+[i^j for i in p] for p in G for j in range(1,16) if j not in p]
    G = np.array(G,np.uint32)
    inv = np.argsort(G,axis=1).astype(np.uint32)
    def images(m,p):
        out = np.zeros(len(p),np.uint32)
        for i in range(16):
            if int(m)>>i&1: out |= np.uint32(1)<<p[:,i]
        return out
    def move(m,p):
        out = np.zeros_like(m)
        for i,j in enumerate(p): out |= ((m>>i)&1)<<int(j)
        return out
    reps,stab=[],[]
    base=np.full(65536,-1,dtype=int)
    back=np.zeros(65536,dtype=int)
    for m in range(0,65536,2):
        if base[m]>=0: continue
        orb=images(m,G)
        v,ind=np.unique(orb,return_index=True)
        base[v]=len(reps); back[v]=ind
        reps.append(m); stab.append(G[orb==m])
    all16=np.arange(65536,dtype=np.uint32)
    tr=all16.copy()
    for a in range(1,16): tr=np.minimum(tr,move(all16,[i^a for i in range(16)]))
    cand=np.unique(tr)
    label=np.full((len(reps),65536),-1,dtype=int)
    ext=[]
    for k,H in enumerate(stab):
        lut=label[k]
        for h in cand:
            if lut[h]>=0: continue
            lut[tr[images(h,H)]]=int(h)
            ext.append(reps[k]|(int(h)<<16))
        lut[:]=lut[tr]
    ext=np.array(ext,np.uint32)
    canon=ext.copy()
    for a in range(1,32):
        p=[0]
        for j in range(1,32):
            if (a&j).bit_count()%2==0 and j not in p: p += [j^i for i in p]
        z=next(j for j in range(1,32) if (a&j).bit_count()%2)
        m=move(ext,np.argsort(p+[z^i for i in p]))
        lo,hi=m&65535,m>>16
        b=base[lo]; pm=inv[back[lo]]
        h=np.zeros_like(hi)
        for i in range(16): h |= ((hi>>i)&1)<<pm[:,i]
        canon=np.minimum(canon,np.array(reps,np.uint32)[b] | (label[b,h].astype(np.uint32)<<16))
    return np.unique(canon)

def bases():
    H,Z,S=[],[],[]
    def visit(s,h,z):
        if s:
            H.append(sum(1<<j for j in h)); Z.append(1<<z); S.append(s+[0]*(5-len(s)))
        for j in range(s[-1]+1 if s else 1,32):
            if j not in h: visit(s+[j],h+[i^j for i in h],z^j)
    visit([],[0],0)
    return np.array(H,np.uint32),np.array(Z,np.uint32),np.array(S,np.uint8)

def numerators(v):
    r=[F(float(z)).limit_denominator(10**7) for z in v]
    den=lcm(*(q.denominator for q in r))
    return np.array([int(q*den) for q in r],dtype=object),den

R=representatives()
assert len(R)==1372
H,Z,S=bases()
x=np.arange(32)
caps=[(3,3),(2,3),(3,2),(2,4)]
order={c:[] for c in caps}
def data(m):
    g=(m>>x)&1
    s=S[(m&H)==Z]
    D=(g[x[:,None]^x[None,:]]!=g[:,None]).astype(np.int8)
    return g,s,D

for m in map(int,R):
    if not m: continue
    g,s,D=data(m)
    C=D[:,s].sum(axis=2,dtype=np.int8)
    for c in caps:
        limits=np.where(g,c[1],c[0])
        sol=linprog(limits,A_ub=-C.T,b_ub=-np.ones(len(s)),method="highs")
        assert sol.success
        y,d=numerators(sol.x)
        assert min(y)>=0 and min(y@C)>=d
        order[c].append((F(int(y@limits),d),m))

# Branch on actual integer type capacities, not on fractional block weights.
# Both pruning bounds and all reported incumbents are checked over Q.
for cap in caps:
    best=F(0)
    witness=None
    nodes=0
    opened=0
    for coarse,m in sorted(order[cap],reverse=True):
        if coarse<=best: break
        opened+=1
        g,s,D=data(m)
        types=np.unique(s)
        types=types[types!=0]
        k=len(types); h=len(s)
        D=D[:,types]
        E=(types[:,None,None]==s[None,:,:]).any(axis=2).astype(np.int8)
        lim=np.where(g,cap[1],cap[0])
        A=np.block([[D,np.zeros((32,h))],[-np.eye(k),E]])
        obj=np.r_[np.zeros(k),-np.ones(h)]
        rhs=np.r_[lim,np.zeros(k)]
        todo=[(np.zeros(k,dtype=int),np.full(k,min(cap),dtype=int))]
        while todo:
            L,U=todo.pop()
            if np.any(D@L>lim): continue
            nodes+=1
            sol=linprog(obj,A_ub=A,b_ub=rhs,
                        bounds=list(zip(L,U))+[(0,None)]*h,method="highs")
            assert sol.success
            dual,d=numerators(-sol.ineqlin.marginals)
            y,p=dual[:32],dual[32:]
            assert min(dual)>=0 and min(p@E)>=d
            residual=p-y@D
            upper=F(int(y@lim+np.maximum(residual*L,residual*U).sum()),d)
            if upper<=best: continue
            w,e=numerators(sol.x[k:])
            load=E@w
            assert min(w)>=0 and np.all(load<=e*U)
            mass=np.maximum(e*L,load)
            assert np.all(D@mass<=e*lim)
            assert F(int(w.sum()),e)==upper
            rounded=np.array([(int(a)+e-1)//e for a in mass],dtype=int)
            bad=np.flatnonzero(D@rounded>lim)
            if not len(bad):
                best=upper
                witness=(hex(m),[(int(a),int(v)) for a,v in zip(types,rounded) if v],
                         [(tuple(int(i) for i in row if i),str(F(int(v),e)))
                          for row,v in zip(s,w) if v])
                todo=[z for z in todo if coarse>best]
                continue
            j=next(j for j in range(k) if D[bad[0],j] and mass[j]%e)
            u=U.copy(); u[j]=int(mass[j])//e
            l=L.copy(); l[j]=u[j]+1
            assert L[j]<=u[j]<l[j]<=U[j]
            todo.extend([(l,U),(L,u)])
    print("caps",cap,"exact rank <=5 maximum",best,"opened orbits",opened,
          "LP nodes",nodes,"witness",witness,flush=True)
```
