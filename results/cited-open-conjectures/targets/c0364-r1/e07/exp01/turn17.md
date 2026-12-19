```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
import ctypes as C, hashlib, shutil, subprocess, tempfile, time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(V)}
edges=defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*a,*b) for a,b in sorted(edges.items()) if len(b)==2]
R=np.zeros((84,45),dtype=np.int16)
for k,(a,b,c,d) in enumerate(rh): R[k,[a,b,c,d]]=[1,1,-1,-1]
paths=[[ix[i,0] for i in range(9)],[ix[8-i,i] for i in range(9)],[ix[0,8-i] for i in range(9)]]
D=np.zeros((3,8,45),dtype=np.int16)
for s,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[s,i,[p,q]]=[-1,1]
bs=[[i for i in range(8) if m>>i&1] for m in range(256)]
rev=[int(f"{m:08b}"[::-1],2) for m in range(256)]
pt=[tuple(reversed([p-t for t,p in enumerate(b)])) for b in bs]
@lru_cache(None)
def lr2(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; used=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; tab[i,j]=v
            total+=go(t+1)
            used[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
F=[]
for r in range(1,8):
    ms=[m for m in range(1,255) if len(bs[m])==r]
    groups=defaultdict(list)
    for m in ms: groups[sum(pt[m])].append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups[sum(pt[i])+sum(pt[j])]:
                if lr2(pt[i],pt[j],pt[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rev[k]))
F.sort()
assert len(F)==8499
fs=[tuple(bytes.fromhex(t)) for t in
    "010180 010240 010420 010810 020220 020410 020808 040408".split()]
idxf=np.array([F.index(f) for f in fs])
ranks=np.array([a.bit_count() for a,b,c in F],dtype=np.int16)
end=(ranks==1)|(ranks==7)
assert end.sum()==72
puzzles=[]
for f in fs:
    h=sum(D[s,bs[m]].sum(axis=0) for s,m in enumerate(f))
    x=linprog(np.random.default_rng(413).random(84),A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=np.flatnonzero(x>.5)
    assert len(S)==7 and np.array_equal(R[S].sum(axis=0),h)
    puzzles.append(np.array([rh[i] for i in S],dtype=np.int32))

# Catalog all trace-integral binary-gap seeds, not merely sums of
# min-affine hives. No restriction on target gap magnitudes is imposed.
gap=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
w=gap@np.arange(1,8,dtype=np.int16)
indicator=np.array([[[int(m>>j&1) for j in range(8)] for m in f] for f in F],dtype=np.int16)
side=[]
for s in range(3):
    a=8*indicator[:,s,:7].cumsum(axis=1)-ranks[:,None]*np.arange(1,8)
    side.append(np.array(gap@a.astype(np.int16).T,dtype=np.int16,order="C"))
from itertools import product
seeds=[]; profiles=[]; budgets=[]; sls=[]; shape=[]; counttrace=0
parts=np.column_stack((gap[:,::-1].cumsum(axis=1)[:,::-1],np.zeros(128,dtype=int)))
for a in range(128):
    b,c=np.where((w[a]+w[:,None]+w[None,:])%8==0); counttrace+=len(b)
    endvals=(side[0][a,end][None,:]+side[1][:,end][b]+side[2][:,end][c])//8
    fv=(side[0][a,idxf][None,:]+side[1][:,idxf][b]+side[2][:,idxf][c])//8
    ok=(endvals.min(axis=1)>=0)&(fv.min(axis=1)<=1)
    b,c,endvals,fv=b[ok],c[ok],endvals[ok],fv[ok]
    for off in range(0,len(b),96):
        bb=b[off:off+96]; cc=c[off:off+96]
        if not len(bb): continue
        v=side[0][a]+side[1][bb]+side[2][cc]
        valid=v.min(axis=1)>=0
        assert np.all(v[valid]%8==0)
        if not np.any(valid): continue
        for j in np.flatnonzero(valid):
            B=int(bb[j]); Cc=int(cc[j]); nu_mask=int(f"{Cc:07b}"[::-1],2)
            n8=(int(w[a])+int(w[B])-int(w[nu_mask]))//8
            nu=parts[nu_mask]+n8
            assert nu[-1]>=0 and np.all(nu>=parts[a])
            seeds.append(a|(B<<7)|(Cc<<14))
            budgets.append((int(endvals[off+j].max()),int(v[j,~end].max())//8))
            sls.append(fv[off+j].tolist())
            shape.append(np.concatenate((parts[a],parts[B],nu)))
seeds=np.array(seeds,dtype=np.int32)
shape=np.ascontiguousarray(shape,dtype=np.int32)
budgets=np.array(budgets,dtype=np.int16)
sls=np.ascontiguousarray(sls,dtype=np.int32)
print("Trace-integral binary-gap triples",counttrace,"feasible seeds hitting a residual facet at 0/1",
      len(seeds),"elapsed",round(time.monotonic()-start,1),flush=True)

# For each seed, list actual LR tableaux (up to 24); convert to hive
# heights H(i,j)=lambda[1:i+j] + entries <=j in rows 1..i+j.
# An enumeration work limit can only weaken this positive certificate.
src=r'''
#include <algorithm>
#include <cassert>
#include <cstring>
struct Enum {
 const int *l,*m,*n,*fac,*rh,*xy;
 unsigned char *out;
 int nc=0,nn=0,vis=0,at[80][2]{},used[8]{},row[8][8]{},tab[8][20]{};
 void found(){
    ++nn;
    int h[45]{};
    for(int k=0;k<45;k++){
       int i=xy[2*k],j=xy[2*k+1];
       for(int r=0;r<i+j;r++){h[k]+=l[r];for(int t=0;t<j;t++)h[k]+=row[r][t];}
    }
    for(int f=0;f<8;f++){
       if(fac[f]>1)continue;
       int sum=0;
       for(int s=0;s<7;s++){
          const int *p=rh+28*f+4*s;
          int z=h[p[0]]+h[p[1]]-h[p[2]]-h[p[3]];
          assert(z>=0);sum+=z;
          if(z && out[8*f+s]<4)++out[8*f+s];
       }
       assert(sum==fac[f]);
       if(out[8*f+7]<4)++out[8*f+7];
    }
 }
 void go(int t){
    if(nn>=24||vis++>=30000)return;
    if(t==nc){found();return;}
    int i=at[t][0],j=at[t][1];
    int lo=(i && j>=l[i-1])?tab[i-1][j]+1:0;
    int hi=(j+1<n[i])?tab[i][j+1]:i;
    for(int v=lo;v<=hi && nn<24 && vis<30000;v++){
       if(used[v]==m[v]||(v&&used[v]==used[v-1]))continue;
       tab[i][j]=v; ++used[v];++row[i][v];
       go(t+1);--used[v];--row[i][v];
    }
 }
};
extern "C" int batch(int N,const int *p,const int *f,const int *rh,const int *xy,unsigned char *out){
 int trunc=0;
 for(int k=0;k<N;k++){
    Enum e{}; e.l=p+24*k;e.m=e.l+8;e.n=e.m+8;e.fac=f+8*k;e.rh=rh;e.xy=xy;e.out=out+64*k;
    for(int i=0;i<8;i++){
       assert(e.n[i]<20);
       for(int j=e.n[i]-1;j>=e.l[i];--j){
           e.at[e.nc][0]=i;e.at[e.nc++][1]=j;
       }
    }
    e.go(0);trunc+=e.vis>=30000;
 }
 return trunc;
}
'''
Q=np.zeros((len(seeds),8,8),dtype=np.uint8)
P=np.ascontiguousarray(puzzles,dtype=np.int32); xy=np.ascontiguousarray(V,dtype=np.int32)
with tempfile.TemporaryDirectory() as td:
    path=Path(td); (path/"count.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                    str(path/"count.cc"),"-o",str(path/"count.so")],check=True)
    lib=C.CDLL(str(path/"count.so"))
    lib.batch.restype=C.c_int; lib.batch.argtypes=[C.c_int]+[C.c_void_p]*5
    trunc=lib.batch(len(seeds),*(a.ctypes.data for a in (shape,sls,P,xy,Q)))
print("Tableau-positive seeds",int(np.sum(Q[:,:,7].max(axis=1)>0)),
      "enumerations hitting node budget",trunc,
      "displaying >=4",int(np.sum(Q[:,:,7].max(axis=1)>=4)),
      "seed and tableau profile digest",hashlib.sha256(seeds.tobytes()+Q.tobytes()).hexdigest(),
      "seconds",round(time.monotonic()-start,1),flush=True)

# Projection: target b with chosen facet at 1, other end-rank slacks >=e,
# middle slacks >=m. For an eligible binary seed B, b-B is dominant by
# gap containment and has nonnegative Horn slacks by the exact profiles.
# At chosen slack zero a seed's hives inject into the total, in one
# unspecified defect class. At slack one the remainder is ON the wall,
# so all seed class labels persist. Never sum counts from two seeds
# within the same class. The Boolean subset transform imposes no gap cap.
cost=np.array([sum(not(m&((1<<j)-(1<<i))) for i,j in combinations(range(8),2))
               for m in range(128)])
ids=np.arange(1<<21,dtype=np.int32)
l=ids&127; m=(ids>>7)&127; n=ids>>14
ok=(np.maximum.reduce((cost[l],cost[m],cost[n]))<=9)&(cost[l]+cost[m]+cost[n]<=13)
assert ok.sum()==638871
topmask=ok&((l&1)==0)&((m&1)==0)
assert topmask.sum()==108269
def closure(a):
    for i in range(21):
        v=a.reshape(-1,2,1<<i)
        np.maximum(v[:,1,:],v[:,0,:],out=v[:,1,:])
def run(i,e,m):
    v=np.zeros(1<<21,dtype=np.uint8)
    t=v.copy()
    # Taking max over all end-rank inequalities (including our chosen
    # one) is harmless: on all eligible seeds its slack there is <=1.
    elig=(budgets[:,0]<=e)&(budgets[:,1]<=m)&(sls[:,i]<=1)
    t[seeds[elig]]=Q[elig,i,7]; closure(t)
    inclass=elig&(sls[:,i]==1)
    for j in range(7):
        a=np.zeros_like(v); a[seeds[inclass]]=Q[inclass,i,j]; closure(a)
        v+=a
    return np.minimum(4,np.maximum(t,v))
for e,m in ((1,2),(2,3),(3,4),(4,6),(6,9),(16,24)):
    if time.monotonic()-start>235: break
    nums=[]; left=[]
    for i,f in enumerate(fs):
        v=run(i,e,m)
        dom=topmask if i==0 else ok
        nums.append(int(np.count_nonzero(dom&(v>=4))))
        if e==16:
            z=np.flatnonzero(dom&(v<4))
            left.append((len(z),None if not len(z) else
                         (int(l[z[0]]),int((ids[z[0]]>>7)&127),int(n[z[0]]),int(v[z[0]]))))
    print("Other end-rank margin / middle-rank margin",e,m,
          "gap supports certified >=4 in the eight facet orbits:",nums,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if left: print("Unresolved by seed-containment alone, number and first mask:",left)
```
