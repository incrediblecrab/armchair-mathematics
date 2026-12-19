```python
from itertools import combinations, product
from collections import Counter
from math import comb
import numpy as np

# Independent check on the same family: the extended plane is represented
# over F4 by adjoining column c1 + omega*c6 to the binary Fano columns.
# Compute chi(-nD) on the dual's wonderful blowup, without simplicial classes.
E=255
def sub(f,g): return f&g==f
lines={225}
for i,j in combinations(range(1,8),2):
    m=sum(1<<(k-1) for k in (i,j,i^j))
    if not sub(m,225): lines.add(m)
lines.update(128|(1<<(i-1)) for i in (2,3,4,5))
def primal(m):
    return m.bit_count() if m.bit_count()<2 else 2 if any(sub(m,l) for l in lines) else 3
r=[m.bit_count()-3+primal(E^m) for m in range(256)]
F=[f for f in range(256) if all(r[f|i]>r[f] for i in (1<<j for j in range(8)) if not f&i)]
T=[13,30,44,76,140]; H=[62,94,77,108,173,204]
grid=np.array(list(product(range(7),repeat=5)),dtype=np.int64)
cuts=[(p,b,[f for f in F if r[f]==r[p]+1 and sub(p,f) and sub(f,b)])
      for p in F for b in F if sub(p,b) and r[b]-r[p]==2]
cuts.sort(key=lambda c:(c[:2]!=(30,E),c[:2]))
data=bytearray()
for u,v in product(range(1,4),repeat=2):
    z={f:u*sub(3,f)+v*sub(12,f) for f in F}
    z.update({31:5,158:5,E:8}); z.update(dict.fromkeys(T+H,0))
    lo=np.zeros((len(grid),6),dtype=np.int64); caps={}; valid=np.ones(len(grid),dtype=bool)
    for p,b,mid in cuts:
        w=Counter(mid); w[p]-=len(mid)-1; w[b]-=1
        lhs=sum(w[f]*z[f] for f in w)+sum(w[f]*grid[:,j] for j,f in enumerate(T) if w[f])
        if b in H:
            j=H.index(b); lo[:,j]=np.maximum(lo[:,j],lhs)
        else:
            s=tuple(j for j,f in enumerate(H) if w[f])
            if s: caps[s]=np.minimum(caps.get(s,100),-lhs)
            else: valid &= lhs<=0
    valid &= (lo<=6).all(axis=1)
    for s,cap in caps.items(): valid &= lo[:,s].sum(axis=1)<=cap
    sets=list(caps)
    idx=[[k for k,s in enumerate(sets) if j in s] for j in range(6)]
    for n in np.flatnonzero(valid):
        h=lo[n].tolist()
        free=[int(np.broadcast_to(caps[s],(len(grid),))[n])-sum(h[j] for j in s) for s in sets]
        prefix=bytes([u,v]+grid[n].tolist())
        def visit(j):
            if j==6:
                data.extend(prefix); data.extend(h); return
            base=h[j]; ks=idx[j]; mx=min([6-base]+[free[k] for k in ks])
            for inc in range(mx+1):
                h[j]=base+inc; visit(j+1)
                if inc<mx:
                    for k in ks: free[k]-=1
            for k in ks: free[k]+=mx
            h[j]=base
        visit(0)
rows=np.frombuffer(data,dtype=np.uint8).reshape(-1,13).astype(np.int64)
N=len(rows)
assert N==10915
z={g:rows[:,0]*sub(3,g)+rows[:,1]*sub(12,g) for g in F}
for j,g in enumerate(T+H,2): z[g]=rows[:,j]
for g,val in ((31,5),(158,5),(E,8)): z[g]=np.full(N,val,dtype=np.int64)
def C(a,k):
    b=1
    for i in range(1,k+1): b=b*(a-i+1)//i
    return b
def chi_parts(n):
    # Blow up points (k=4), lines (k=3), then planes (k=2).
    # At each center Z the normal bundle is U^{oplus k}. Adding jE
    # contributes (-1)^(k-1) C(j-1,k-1) chi_Z(-nD_pre|Z + jU).
    out=[np.full(N,C(4-8*n,4),dtype=np.int64)]+[np.zeros(N,dtype=np.int64) for _ in range(3)]
    for f in F:
        k=r[f]
        if not 2<=k<=4 or not z[f].any(): continue
        pts=[g for g in F if r[g]==4 and sub(f,g)]
        lns=[g for g in F if r[g]==3 and sub(f,g)]
        if k==4:
            out[1]-=C(n*z[f],4)
        elif k==3:
            Ddeg=8-sum(z[g] for g in pts)
            Udeg=1-len(pts)
            for j in range(3,n*int(z[f].max())+1):
                out[2]+=(n*z[f]>=j)*comb(j-1,2)*(1-n*Ddeg+j*Udeg)
        else:
            # Z = Bl_pts(P^2); each contained strict line is h - sum e_P.
            Dh=8-sum(z[g] for g in lns)
            Uh=1-len(lns)
            De=[sum(z[g] for g in lns if sub(g,p))-z[p] for p in pts]
            Ue=[sum(sub(g,p) for g in lns)-1 for p in pts]
            for j in range(2,n*int(z[f].max())+1):
                s=-n*Dh+j*Uh
                euler=C(s+2,2)-sum(C(-n*d+j*u,2) for d,u in zip(De,Ue))
                out[3]-=(n*z[f]>=j)*(j-1)*euler
    return out
parts=[chi_parts(n) for n in range(5)]
chi=[sum(p) for p in parts]
Q=chi[1]
V=sum((-1)**(4-n)*comb(4,n)*chi[n] for n in range(5))
print("independent (sign V, sign Q)",sorted(Counter(zip(np.sign(V).tolist(),np.sign(Q).tolist())).items()))
neg=(V>0)&(Q<0)
excess=z[31]+z[108]+z[140]-8-2*z[12]
print("partition-cut excess for all V>0,Q<0 rows",sorted(Counter(excess[neg].tolist()).items()))
assert neg.sum()==40 and (excess[neg]>0).all()
for name,row in [
    ("nonnef",[3,1,1,2,1,1,1,2,2,1,6,1,1]),
    ("nef-nonbig",[3,2,2,2,2,2,5,2,2,2,2,5,5]),
    ("nef-big",[2,2,2,2,2,2,5,2,2,2,2,5,5])]:
    i,=np.flatnonzero((rows==row).all(axis=1))
    print(name,"chi(-nD), n=0..4",[int(c[i]) for c in chi],
          "V,Q",int(V[i]),int(Q[i]),"Q by (ambient,points,lines,planes)",[int(a[i]) for a in parts[1]])
```
