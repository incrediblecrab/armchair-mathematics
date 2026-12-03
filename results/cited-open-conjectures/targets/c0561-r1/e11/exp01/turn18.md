```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# A certificate with slack excludes more than one envelope. If O is a
# selected off-layer orbit and G0 consists of O and the selected main
# layer, then Delta(G) <= Delta(G0) + 10*|G\G0|, since h7 is monotone.
# Use that inequality first, then test multi-pin envelopes that survive.
C = r'''
#include <stdint.h>
typedef uint64_t U;
static U half[6],low[1024],seven[1024];
void init(void){
 for(int i=0;i<65536;i++){int k=__builtin_popcount(i);
  if(k<=6)low[i>>6]|=(U)1<<(i&63);if(k==7)seven[i>>6]|=(U)1<<(i&63);}
 for(int j=0;j<6;j++)for(int t=0;t<64;t++)if(!(t>>j&1))half[j]|=(U)1<<t;
}
void rows(uint8_t *ok,uint16_t *idx,int *ren,int ng,int no,int *out){
 for(int h=0;h<no;h++,out+=ng+1){
  uint16_t *id=idx+(h/2)*65536;int flip=(h&1)?65535:0;U z[1024];
  for(int k=0;k<1024;k++){
   U a=0;for(int t=0;t<64;t++)a|=(U)ok[id[(64*k+t)^flip]]<<t;
   for(int j=0;j<6;j++){int d=1<<j;a=((a|(a>>d))&half[j])|((a&(a<<d))&~half[j]);}
   z[k]=a;
  }
  for(int j=0;j<10;j++){int d=1<<j;
   for(int k=0;k<1024;k+=2*d)for(int t=0;t<d;t++){
    U a=z[k+t],b=z[k+t+d];z[k+t]=a|b;z[k+t+d]=a&b;}}
  for(int k=0;k<1024;k++){
   out[0]+=__builtin_popcountll(z[k]&low[k]);U a=z[k]&seven[k];
   while(a){out[1+ren[id[64*k+__builtin_ctzll(a)]]]++;a&=a-1;}}
 }
}
'''
def run(lib):
    I=ct.c_int;P=ct.c_void_p
    lib.rows.argtypes=[P,P,P,I,I,P];lib.rows.restype=None;lib.init()
    def ptr(a):return ct.c_void_p(a.ctypes.data)
    pw=[1]
    for _ in range(15):
        u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={a:i for i,a in enumerate(pw[:-1])}
    mul=np.array([[0 if not x else pw[(lg[x]+e)%15] for x in range(16)]
                  for e in range(15)],dtype=np.int32)
    def extend(v):
        if len(v)==16:yield v;return
        for b in range(1,16):
            if b not in v:yield from extend(v+[b^x for x in v])
    GL=np.array(list(extend([0])),dtype=np.int32)
    def tables(pm):
        T=[]
        for off in (0,8):
            v=np.zeros((256,len(pm)),dtype=np.uint16)
            for t in range(1,256):v[t]=v[t&(t-1)]|(1<<pm[:,off+(t&-t).bit_length()-1])
            T.append(v)
        return T
    def img(s,T):return T[0][s&255]|T[1][s>>8]
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    def bits(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x^=b
    def mask(it):return sum(1<<int(i) for i in it)
    rng=np.random.default_rng(11618)
    perm=np.zeros((128,65536),dtype=np.uint16)
    p=np.array([rng.permutation(16) if i else np.arange(16) for i in range(len(perm))])
    for j in range(16):perm[:,1<<j:2<<j]=perm[:,:1<<j]|(1<<p[:,j,None])
    for m in (5,3,1):
        start=monotonic(); deadline=start+78
        T=tables(np.array([mul[e]^b for e in range(0,15,15//m) for b in range(16)]))
        oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
        for s in range(65536):
            if oid[s]<0:
                orb=np.unique(img(s,T));oid[orb]=len(w);reps.append(s);w.append(len(orb))
        n=len(w);rk=np.array([s.bit_count() for s in reps]);w=np.array(w,dtype=np.int32)
        ordidx=oid[perm].astype(np.uint16);seven=np.flatnonzero(rk==7)
        if m==1:normal=GL
        else:
            yes=np.zeros(len(GL),dtype=bool)
            for t in range(1,m):
                if np.gcd(t,m)==1:
                    yes|=np.all(GL[:,mul[15//m]]==mul[(t*15//m)%15][GL],axis=1)
            normal=GL[yes]
        NT=tables(normal)
        canon=np.array([oid[img(s,NT)].min() for s in reps])
        normalpins=np.flatnonzero(canon==np.arange(n)).tolist()
        comp=[mask(np.unique(np.r_[oid[sub(s)],oid[s|sub(65535^s)]])) for s in reps]
        RM=[mask(np.flatnonzero(rk==k)) for k in range(17)]
        wc=[(int(v),mask(np.flatnonzero(w==v))) for v in set(w)]
        def mass(K):return sum(v*(K&q).bit_count() for v,q in wc)
        def vec(K):
            return np.unpackbits(np.frombuffer(K.to_bytes((n+7)//8,'little'),
                                              dtype=np.uint8),bitorder='little')[:n].copy()
        stab={i:np.flatnonzero(oid[img(reps[i],NT)]==i) for i in normalpins}
        def acts(i,js):
            s=reps[i]
            return oid[NT[0][s&255,js]|NT[1][s>>8,js]]
        def classes(fix):
            ren=np.zeros(n,dtype=np.int32)
            c=[int(acts(int(j),fix).min()) for j in seven]
            _,ix=np.unique(c,return_inverse=True)
            ren[seven]=ix
            ws=np.bincount(ix,weights=w[seven]).astype(np.int64)
            assert ws.sum()==11440
            return ren,ws
        fclasses={}
        def cert(V,fix,target,cachekey=None):
            best=10*(mass(V)-8008)
            if best<=target:return best
            if cachekey is None:ren,ws=classes(fix)
            else:
                if cachekey not in fclasses:fclasses[cachekey]=classes(fix)
                ren,ws=fclasses[cachekey]
            ok=vec(V);g=len(ws);prev=0;out=np.zeros((256,1+g),dtype=np.int32)
            for nr in (2,16,64,256):
                lib.rows(ptr(ok),ptr(ordidx[prev//2:]),ptr(ren),g,nr-prev,ptr(out[prev:]))
                prev=nr
                l=out[:nr,0].astype(np.int64);A=out[:nr,1:].astype(np.int64)
                def exact(z):
                    den=int(z.sum())
                    return (10*int(z@l)-80080*den+
                            int(np.maximum(0,10*(z@A)-3*den*ws).sum()))//den
                best=min(best,exact(np.ones(nr,dtype=np.int64)),
                         int((10*l-80080+np.maximum(0,10*A-3*ws).sum(axis=1)).min()))
                if best<=target:return best
                if nr>=16:
                    sol=linprog(np.r_[l,np.ones(g)],
                                A_ub=np.hstack((A.T,-np.eye(g))),b_ub=.3*ws,
                                A_eq=np.r_[np.ones(nr),np.zeros(g)][None,:],b_eq=[1],
                                bounds=(0,None),method='highs')
                    if sol.success:
                        z=np.rint(sol.x[:nr]*1000000).astype(np.int64)
                        assert z.sum()>0
                        best=min(best,exact(z))
                    if best<=target:return best
            return best
        singles={}
        for k in (6,7,8):
            for i in normalpins:
                if rk[i]==k:continue
                V=(RM[k]&~comp[i])|(1<<i)
                singles[k,i]=cert(V,stab[i],-160*m,i)
            crit=[(rk[i],int(w[i])+max(0,(-u)//10)+1) for (j,i),u in singles.items()
                  if j==k and rk[i] in (7,8,9) and u<=0]
            print('order',m,'main rank',k,
                  'necessary total off-layer mass by critical pin rank (minimum over pins)',
                  {int(r):min(v for t,v in crit if t==r) for r in sorted(set(t for t,v in crit))},
                  'single-pin upper >0',sum(u>0 for (j,i),u in singles.items() if j==k),
                  flush=True)
        for k in (6,7,8):
            st=Counter();worst=None;pending=[];all_done=True
            for i in normalpins:
                if rk[i]==k:continue
                ui=singles[k,i];wi=int(w[i])
                if ui+160*m<=0:continue
                for j in range(n):
                    if rk[j]==k or i>canon[j] or comp[i]>>j&1:continue
                    if min(ui+10*int(w[j]),singles[k,int(canon[j])]+10*wi)<=0:continue
                    V=(RM[k]&~(comp[i]|comp[j]))|(1<<i)|(1<<j)
                    if mass(V)<=8008:continue
                    ax=acts(j,stab[i])
                    if ax.min()!=j:continue
                    pending.append((i,j,V,stab[i][ax==j]))
            for ii,(i,j,V,fix) in enumerate(pending):
                if monotonic()>deadline:all_done=False;break
                u=cert(V,fix,0);st['nonpositive' if u<=0 else 'open']+=1
                if worst is None or u>worst[0]:worst=(u,hex(reps[i]),hex(reps[j]),mass(V))
                if u>0:
                    F=np.flatnonzero(vec(V)[oid])
                    h7=sum(int(w[t]) for t in seven if len(np.unique(F&reps[t]))==128)
                    d=10*(len(F)-8008)-3*h7
                    if d>0:
                        h8=sum(int(w[t]) for t in np.flatnonzero(rk==8)
                               if len(np.unique(F&reps[t]))==256)
                        if not h8:
                            print('POSITIVE main rank,off pins,order,size,h7,h8,Delta',
                                  k,hex(reps[i]),hex(reps[j]),m,len(F),h7,h8,d,flush=True)
                            return
            print('order',m,'main rank',k,'two off-orbit cases left after slack and size',
                  len(pending),'tested',dict(st),'complete',all_done,'worst',worst,
                  'seconds',round(monotonic()-start,2),flush=True)
        del ordidx,NT
with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'slack.c';so=Path(d)/'slack.so';c.write_text(C)
    subprocess.run(['cc','-O3','-march=native','-std=c11','-shared','-fPIC',
                    str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```
