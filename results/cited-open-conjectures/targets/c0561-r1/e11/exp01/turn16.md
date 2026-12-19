```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from time import monotonic
from math import comb
import numpy as np

# Exhaust nonadjacent two-rank strata for the smaller multiplier groups.
# Enumerate closed compatible rectangles, but impose the stronger of
# the majority-mass and LYM thresholds on the large side. Normalize the
# first orbit on the other side under its full linear normalizer.
C=r'''
#include <stdint.h>
typedef uint64_t U;
static U half[6],lo[1024],sv[1024];
void init(void){
 for(int i=0;i<65536;i++){int k=__builtin_popcount(i);
  if(k<=6)lo[i>>6]|=(U)1<<(i&63);if(k==7)sv[i>>6]|=(U)1<<(i&63);}
 for(int j=0;j<6;j++)for(int t=0;t<64;t++)if(!(t>>j&1))half[j]|=(U)1<<t;
}
int cert(uint8_t *ok,uint16_t *idx,int *ren,int n,int*w,int no,int *used){
 int cnt[5000]={0},ls=0,best=1000000;
 for(int h=0;h<no;h++){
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
   ls+=__builtin_popcountll(z[k]&lo[k]);U a=z[k]&sv[k];
   while(a){cnt[ren[id[64*k+__builtin_ctzll(a)]]]++;a&=a-1;}}
  int den=h+1,num=10*ls-80080*den;
  for(int j=0;j<n;j++){int v=10*cnt[j]-3*den*w[j];if(v>0)num+=v;}
  int ub=num>=0?num/den:-((-num+den-1)/den);
  if(ub<best)best=ub;*used=den;if(best<=0)break;
 }
 return best;
}
'''
def run(lib):
    I=ct.c_int;P=ct.c_void_p
    lib.cert.argtypes=[P,P,P,I,P,I,P];lib.cert.restype=I;lib.init()
    def ptr(a):return ct.c_void_p(a.ctypes.data)
    pw=[1]
    for _ in range(15):
        u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
    assert len(set(pw[:-1]))==15 and pw[-1]==1
    lg={a:i for i,a in enumerate(pw[:-1])}
    mul=np.array([[0 if not x else pw[(lg[x]+e)%15] for x in range(16)]
                  for e in range(15)],dtype=np.int32)
    def extend(v):
        if len(v)==16:yield v;return
        for b in range(1,16):
            if b not in v:yield from extend(v+[b^x for x in v])
    GL=np.array(list(extend([0])),dtype=np.int32)
    assert GL.shape==(20160,16)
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
    rng=np.random.default_rng(116)
    perm=np.zeros((96,65536),dtype=np.uint16)
    p=np.array([rng.permutation(16) if i else np.arange(16) for i in range(len(perm))])
    for j in range(16):perm[:,1<<j:2<<j]=perm[:,:1<<j]|(1<<p[:,j,None])
    for m in (5,3,1):
        start=monotonic()
        pm=np.array([mul[e]^b for e in range(0,15,15//m) for b in range(16)])
        T=tables(pm);oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
        for s in range(65536):
            if oid[s]<0:
                orb=np.unique(img(s,T));oid[orb]=len(w);reps.append(s);w.append(len(orb))
        n=len(w);assert n<5000
        rk=np.array([s.bit_count() for s in reps]);w=np.array(w,dtype=np.int32)
        ordidx=oid[perm].astype(np.uint16);seven=np.flatnonzero(rk==7)
        ren=np.zeros(n,dtype=np.int32);ren[seven]=np.arange(len(seven))
        ws=w[seven].copy()
        if m==1:normal=GL
        else:
            yes=np.zeros(len(GL),dtype=bool)
            for t in range(1,m):
                if np.gcd(t,m)==1:
                    yes|=np.all(GL[:,mul[15//m]]==mul[(t*15//m)%15][GL],axis=1)
            normal=GL[yes]
        NT=tables(normal);canon=np.array([oid[img(s,NT)].min() for s in reps])
        comp=[set(oid[sub(s)])|set(oid[s|sub(65535^s)]) for s in reps]
        if m==5:pairs=[(5,9),(5,8),(6,9),(5,7)]
        else:pairs=[(4,9),(4,8),(5,9),(4,7),(5,8),(6,9)]
        for a,b in pairs:
            begin=monotonic();stats=Counter();worst=None;seen=set()
            budget=(18 if m==5 else 13)
            def examine(globalids):
                nonlocal worst
                key=tuple(sorted(globalids))
                if key in seen:return
                seen.add(key);stats['envelopes']+=1
                ok=np.zeros(n,dtype=np.uint8);ok[list(key)]=1
                used=np.zeros(1,dtype=np.int32)
                u=lib.cert(ptr(ok),ptr(ordidx),ptr(ren),len(seven),ptr(ws),
                           2*len(perm),ptr(used))
                stats['shift excluded' if u<=0 else 'unresolved']+=1
                if worst is None or u>worst[0]:worst=(u,int(w[list(key)].sum()),int(used[0]))
                if u>0:
                    F=np.flatnonzero(ok[oid])
                    h7=sum(int(w[i]) for i in seven if len(np.unique(F&reps[i]))==128)
                    d=10*(len(F)-8008)-3*h7
                    if d>0:
                        h8=sum(int(w[i]) for i in np.flatnonzero(rk==8)
                               if len(np.unique(F&reps[i]))==256)
                        if not h8:
                            print('POSITIVE',m,a,b,len(F),h7,h8,d,[hex(reps[i]) for i in key],flush=True)
                            raise ArithmeticError
            try:
                for lr,rr in [(b,a),(a,b)]:
                    L=np.flatnonzero(rk==lr).tolist();R=np.flatnonzero(rk==rr).tolist()
                    ltot,rtot=comb(16,lr),comb(16,rr)
                    threshold=4005
                    if rtot<8009 and ltot>rtot:
                        threshold=max(threshold,((8009-rtot)*ltot+ltot-rtot-1)//(ltot-rtot))
                    if ltot<threshold:continue
                    classes=[(int(v),mask(j for j,i in enumerate(L) if w[i]==v))
                             for v in set(w[L])]
                    rc=[(int(v),mask(j for j,i in enumerate(R) if w[i]==v))
                        for v in set(w[R])]
                    def lm(x):return sum(v*(x&z).bit_count() for v,z in classes)
                    def rm(x):return sum(v*(x&z).bit_count() for v,z in rc)
                    bad=[mask(j for j,i in enumerate(L) if i in comp[v]) for v in R]
                    full=(1<<len(L))-1
                    for pin,q in enumerate(R):
                        if canon[q]!=q:continue
                        if monotonic()-begin>budget:raise TimeoutError
                        X=full&~bad[pin];mx=lm(X)
                        if mx<threshold:continue
                        # Any mixed family can normalize its least pin.
                        # The resulting restricted universe suffices;
                        # closed rectangles need only be maximal there.
                        domain=mask(j for j,v in enumerate(R) if canon[v]>=q)
                        Y=mask(j for j in bits(domain) if not bad[j]&X)
                        assert Y>>pin&1
                        def walk(X,Y,cand,mx):
                            stats['nodes']+=1
                            if monotonic()-begin>budget:raise TimeoutError
                            if mx+rm(Y)>8008:
                                examine([L[j] for j in bits(X)]+[R[j] for j in bits(Y)])
                            while cand:
                                e=cand&-cand;cand^=e;j=e.bit_length()-1
                                Z=X&~bad[j];mz=lm(Z)
                                if mz<threshold:continue
                                # Closure must not introduce an earlier
                                # unselected index (Close-by-One test).
                                earlier=(domain&~Y)&(e-1)
                                if any(not bad[t]&Z for t in bits(earlier)):continue
                                C=Y|e|mask(t for t in bits(cand) if not bad[t]&Z)
                                if mz+rm(C|cand)>8008:walk(Z,C,cand&~C,mz)
                        walk(X,Y,domain&~Y,mx)
                complete=True
            except TimeoutError:complete=False
            print('order',m,'ranks',a,b,'complete',complete,dict(stats),
                  'largest (upper,size,orders)',worst,'seconds',round(monotonic()-begin,2),flush=True)
        print('order elapsed',m,round(monotonic()-start,2),flush=True)
with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'shift.c';so=Path(d)/'shift.so';c.write_text(C)
    subprocess.run(['cc','-O3','-march=native','-std=c11','-shared','-fPIC',
                    str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```
