```python
import numpy as np
from collections import Counter
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from time import monotonic

# A missing trace is one choice per face, not an independent choice
# per member orbit. Keep its whole distribution when relaxing to an LP.
# Average the relaxation over the semilinear normalizer, not the family.
def experiment(m):
    now=monotonic()
    pw=[1]
    for _ in range(15):
        u=2*pw[-1]; pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={a:i for i,a in enumerate(pw[:-1])}
    desc=[(b,e,f) for b in range(16) for e in range(15) for f in range(4)]
    p=np.array([[b if x==0 else b^pw[(e+(1<<f)*lg[x])%15]
                 for x in range(16)] for b,e,f in desc],dtype=np.int32)
    group=np.array([i for i,(b,e,f) in enumerate(desc) if f==0 and e%(15//m)==0])
    tabs=[]
    for off in (0,8):
        a=np.zeros((256,len(p)),dtype=np.uint16)
        for t in range(1,256):
            a[t]=a[t&(t-1)]|(1<<p[:,off+(t&-t).bit_length()-1])
        tabs.append(a)
    def images(s,indices):
        return tabs[0][s&255,indices]|tabs[1][s>>8,indices]
    def orbits(indices):
        oid=np.full(65536,-1,dtype=np.int32); reps=[]; weights=[]
        for t in range(65536):
            if oid[t]<0:
                orb=np.unique(images(t,indices))
                oid[orb]=len(reps); reps.append(t); weights.append(len(orb))
        return oid,reps,weights
    oid,reps,w=orbits(group)
    noid,nr,nw=orbits(slice(None))
    N=len(nr); n=len(reps)
    rank=np.array([s.bit_count() for s in nr])
    norm=noid[reps]
    def subs(s):
        a=[0]
        while s:
            b=s&-s; s-=b; a += [v|b for v in a]
        return np.array(a,dtype=np.int32)
    # x_i = selection frequency; z_i = cumulative chain potential.
    # In each original integral family z_i can be taken as maximum
    # selected weight (0 or 1) along a chain ending at orbit i.
    obj=list(-10*np.array(nw))+[0]*N
    rows=[]; rhs=[]
    def row(coeff,b):
        rows.append(coeff); rhs.append(b)
    for i,s in enumerate(nr):
        row([(i,1),(N+i,-1)],0)
        for j in set(int(noid[s^(1<<k)]) for k in range(16) if s>>k&1):
            row([(i,1),(N+j,1),(N+i,-1)],0)
    # The 'no shattered 8-face' constraint also implies |G|<=11440
    # by the n=2d+2 result in the supplied log. Keep separate results
    # without using that theorem.
    for i,s in enumerate(nr):
        k=rank[i]
        if k not in (7,8): continue
        a=subs(s); b=subs(65535^s)
        hits=np.zeros((len(a),n),dtype=np.uint8)
        hits[np.arange(len(a))[:,None],oid[a[:,None]|b]]=1
        stab=np.where(images(s,slice(None))==s)[0]
        tc={}; classes=[]
        for j,t in enumerate(a.tolist()):
            if t not in tc:
                orb=np.unique(images(t,stab)).tolist()
                for y in orb: tc[y]=len(classes)
                classes.append([])
            classes[tc[t]].append(j)
        off=len(obj)
        obj.extend([-3*nw[i] if k==7 else 0]*len(classes))
        row([(off+j,1) for j in range(len(classes))],1)
        if k==8: row([(off+j,-1) for j in range(len(classes))],-1)
        count=np.array([hits[C].sum(axis=0) for C in classes],dtype=np.int16).T
        sizes=np.array(list(map(len,classes)))
        # Every selected member orbit is disjoint from ALL missing
        # trace options that it supplies. Collapse identical inequalities.
        unique=np.unique(np.column_stack((norm,count)),axis=0)
        for v in unique:
            j=int(v[0]); nz=np.flatnonzero(v[1:])
            if len(nz):
                row([(j,1)]+[(off+int(q),int(v[1+q])/int(sizes[q])) for q in nz],1)
    def solve(label,extra=[]):
        rr=rows+[r for r,b in extra]; bb=rhs+[b for r,b in extra]
        ii=[];jj=[];dd=[]
        for i,r in enumerate(rr):
            for j,d in r: ii.append(i); jj.append(j); dd.append(d)
        A=coo_matrix((dd,(ii,jj)),shape=(len(rr),len(obj))).tocsr()
        sol=linprog(obj,A_ub=A,b_ub=bb,bounds=(0,1),method='highs')
        assert sol.success,sol.message
        x=sol.x[:N]
        profile=[round(float(np.dot(np.array(nw)[rank==k],x[rank==k])),2)
                 for k in range(17)]
        print('order',m,label,'variables,rows,nnz',len(obj),len(rr),A.nnz,
              'LP Delta (diagnostic)',round(-sol.fun-114400,6),
              'nonzero rank masses',[(k,v) for k,v in enumerate(profile) if v],
              flush=True)
    solve('trace/chain')
    solve('plus size theorem',[([(i,int(wi)) for i,wi in enumerate(nw)],11440)])
    # Exact check on every pure layer, simultaneously for all the symmetry
    # classes: monotone coordinate downshifts send G inside the shifted
    # k-layer and inside Sh(G). Average all coordinate orders; at size 7
    # every face has identical probability of belonging to the shifted
    # layer. Only one order needs computing to get the exact numerator.
    if m==15:
        pop=np.array([t.bit_count() for t in range(65536)])
        out=[]
        for k in range(17):
            z=pop==k
            for d in range(16):
                a=z.reshape(-1,2,1<<d); old=a[:,0].copy()
                a[:,0]|=a[:,1]; a[:,1]&=old
            l=np.count_nonzero(z&(pop<=6)); h=np.count_nonzero(z&(pop==7))
            out.append((k,l,h,10*(l-8008)+max(0,10*h-3*11440)))
        print('pure layers (rank, shifted <=6, shifted 7, exact Delta upper)',out,flush=True)
    print('seconds',round(monotonic()-now,2),flush=True)

for m in (15,5,3):
    experiment(m)
```
