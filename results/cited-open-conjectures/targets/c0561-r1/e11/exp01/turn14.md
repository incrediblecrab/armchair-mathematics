```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from time import monotonic
from collections import Counter
import numpy as np

# One off-layer orbit, arbitrary subfamily on the main layer. The entire
# envelope is invariant under the stabilizer of the pin orbit in the
# affine normalizer. Average over THAT stabilizer: the selected subfamily
# need not itself have the larger symmetry for this upper bound to hold.
C=r'''
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
static U half[6],lo[1024],sv[1024];
void init(void){
 for(int i=0;i<65536;i++){int k=__builtin_popcount(i);
  if(k<=6)lo[i>>6]|=(U)1<<(i&63);if(k==7)sv[i>>6]|=(U)1<<(i&63);}
 for(int j=0;j<6;j++)for(int t=0;t<64;t++)if(!(t>>j&1))half[j]|=(U)1<<t;
}
void batch(uint8_t *E,uint16_t *face,int ng,int *w,uint16_t *orders,int no,
           int *den,int64_t *ls,int64_t *cnt,int *best){
 for(int h=0;h<no;h++,orders+=65536){
  for(int flip=0;flip<2;flip++){
   U z[1024];int f=flip?65535:0;
   for(int k=0;k<1024;k++){
    U a=0;for(int t=0;t<64;t++)a|=(U)E[orders[(64*k+t)^f]]<<t;
    for(int j=0;j<6;j++){int d=1<<j;a=((a|(a>>d))&half[j])|((a&(a<<d))&~half[j]);}
    z[k]=a;
   }
   for(int j=0;j<10;j++){int d=1<<j;
    for(int k=0;k<1024;k+=2*d)for(int t=0;t<d;t++){
     U a=z[k+t],b=z[k+t+d];z[k+t]=a|b;z[k+t+d]=a&b;}}
   for(int k=0;k<1024;k++){
    *ls+=__builtin_popcountll(z[k]&lo[k]);U a=z[k]&sv[k];
    while(a){cnt[face[orders[64*k+__builtin_ctzll(a)]]]++;a&=a-1;}}
   (*den)++;int64_t num=10*(*ls)-(int64_t)80080*(*den);
   for(int j=0;j<ng;j++){
    int64_t v=10*cnt[j]-(int64_t)3*(*den)*w[j];if(v>0)num+=v;}
   int u=num>=0?num/(*den):-((-num+*den-1)/(*den));
   if(u<*best)*best=u;
   if(*best<=0)return;
  }
 }
}
'''
def run(lib):
    I=ct.c_int;P=ct.c_void_p
    lib.batch.argtypes=[P,P,I,P,P,I,P,P,P,P];lib.batch.restype=None
    lib.init()
    def ptr(a):return ct.c_void_p(a.ctypes.data)
    pw=[1]
    for _ in range(15):
        u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={x:i for i,x in enumerate(pw[:-1])}
    G=np.array([[b if not x else b^pw[(e+lg[x])%15] for x in range(16)]
                for e in range(15) for b in range(16)],dtype=np.int32)
    # Construct GL(4,2) as all ordered independent columns.
    def extend(v):
        if len(v)==16:
            yield v;return
        for b in range(1,16):
            if b not in v:yield from extend(v+[b^x for x in v])
    GL=np.array(list(extend([0])),dtype=np.int32)
    assert GL.shape==(20160,16)
    def tables(p):
        a=[]
        for off in (0,8):
            z=np.zeros((256,len(p)),dtype=np.uint16)
            for t in range(1,256):z[t]=z[t&(t-1)]|(1<<p[:,off+(t&-t).bit_length()-1])
            a.append(z)
        return a
    def img(s,t):return t[0][s&255]|t[1][s>>8]
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    pop=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
    rng=np.random.default_rng(20261202)
    def orderblock(first):
        out=np.zeros((32,65536),dtype=np.uint16)
        p=np.array([np.arange(16) if first and h==0 else rng.permutation(16)
                    for h in range(32)])
        for j in range(16):out[:,1<<j:2<<j]=out[:,:1<<j]|(1<<p[:,j,None])
        return out
    start=monotonic()
    for m in (15,5,3,1):
        aidx=[16*e+b for e in range(0,15,15//m) for b in range(16)]
        T=tables(G[aidx])
        oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
        for s in range(65536):
            if oid[s]<0:
                o=np.unique(img(s,T));oid[o]=len(w);reps.append(s);w.append(len(o))
        if m==1:normal=GL
        else:
            mul=G[16*(15//m)]
            valid=np.zeros(len(GL),dtype=bool)
            for j in range(1,m):
                if np.gcd(j,m)==1:
                    mj=G[16*((j*(15//m))%15)]
                    valid|=np.all(GL[:,mul]==mj[GL],axis=1)
            normal=GL[valid]
        NT=tables(normal);r=np.array([s.bit_count() for s in reps])
        seven=np.flatnonzero(r==7);eight=np.flatnonzero(r==8)
        wn=np.array(w);pins=[i for i,s in enumerate(reps) if oid[img(s,NT)].min()==i]
        cases=[]; trivial=Counter();total=Counter()
        for i in pins:
            s=reps[i]
            classes=None
            for k in (6,7,8):
                if r[i]==k or (k==8 and r[i]>8):continue
                total[k]+=1
                ban=np.unique(oid[np.r_[sub(s),s|sub(65535^s)]])
                ok=(r==k);ok[ban]=False;ok[i]=True
                size=int(wn[ok].sum())
                if size<=8008:
                    trivial[k]+=1;continue
                if classes is None:
                    fix=oid[img(s,NT)]==i
                    c=np.array([oid[img(reps[j],NT)[fix]].min() for j in seven])
                    _,ix=np.unique(c,return_inverse=True)
                    nr=np.zeros(len(reps),dtype=np.uint16);nr[seven]=ix
                    face=nr[oid]
                    weights=np.bincount(ix,weights=wn[seven]).astype(np.int32)
                    assert weights.sum()==11440
                    classes=face,weights
                face,weights=classes
                E=ok[oid].astype(np.uint8)
                cases.append((k,i,E,face,weights,np.zeros(1,np.int32),
                              np.zeros(1,np.int64),np.zeros(len(weights),np.int64),
                              np.array([10*(size-8008)],np.int32)))
        print('order',m,'linear normalizer',len(normal),'pin representatives',len(pins),
              'all cases by main rank',dict(total),'size-only exclusions',dict(trivial),flush=True)
        solved=Counter();maxorders=Counter();worst=Counter()
        left=cases
        # All strata see the same orders in each round; no incomplete
        # stratum is reported as an exclusion. Subfamilies of the four
        # pure boundary layers already have exact maximum zero.
        for batch in range(96):
            if not left or monotonic()-start>229:break
            orders=orderblock(batch==0);rest=[]
            for case in left:
                k,i,E,face,weights,den,ls,cnt,best=case
                lib.batch(ptr(E),ptr(face),len(weights),ptr(weights),ptr(orders),len(orders),
                          ptr(den),ptr(ls),ptr(cnt),ptr(best))
                if best[0]<=0:
                    solved[k]+=1;maxorders[k]=max(maxorders[k],int(den[0]))
                else:rest.append(case)
            left=rest
        print('order',m,'whole-envelope shift exclusions',dict(solved),'max orders used',
              dict(maxorders),'unresolved',dict(Counter(c[0] for c in left)),
              'elapsed',round(monotonic()-start,2),flush=True)
        for k,i,E,face,weights,den,ls,cnt,best in left:
            F=np.flatnonzero(E)
            h7=sum(w[j] for j in seven if len(np.unique(F&reps[j]))==128)
            delta=10*(len(F)-8008)-3*h7
            if delta<=0:continue
            h8=sum(w[j] for j in eight if len(np.unique(F&reps[j]))==256)
            if not h8:
                print('POSITIVE SECTION main rank,off-orbit rep,order,size,h7,h8,delta',
                      k,hex(reps[i]),m,len(F),h7,h8,delta,flush=True)
                return
        if left:
            print('largest unresolved bounds (upper,main rank,pin,number of orders)',
                  sorted([(int(be[0]),k,hex(reps[i]),int(de[0]))
                          for k,i,E,f,ww,de,l,c,be in left],reverse=True)[:5],flush=True)

with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'env.c';so=Path(d)/'env.so';c.write_text(C)
    subprocess.run(['cc','-O3','-march=native','-std=c11','-shared','-fPIC',
                    str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```
