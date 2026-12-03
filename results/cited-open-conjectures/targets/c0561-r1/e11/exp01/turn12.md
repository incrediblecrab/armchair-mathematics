```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from time import monotonic
import numpy as np

# Every family on two variable ranks extends to a maximal compatible
# rectangle. Fixed pins may occupy other ranks. Certify the WHOLE
# down-set of subfamilies of each rectangle, not only the rectangle.
C = r'''
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t U;
typedef struct {
 int n,m,rev,threshold,pinmass,cap,wx[4][65536],wy[4][65536];
 U all,other,bad[64],*out; int w[64],v[64];
 U nodes,nr;
} Ctx;
static int mass(U x,int a[4][65536]){
 return a[0][x&65535]+a[1][(x>>16)&65535]+a[2][(x>>32)&65535]+a[3][x>>48];
}
static void walk(Ctx*c,U X,U Y,int start,int mx,int my){
 c->nodes++;
 if(mx<c->threshold)return;
 if(mx+my+c->pinmass>8008 && (!c->rev || my<c->threshold)){
  if(c->nr<c->cap){c->out[2*c->nr]=X;c->out[2*c->nr+1]=Y;}
  c->nr++;
 }
 U cand=(c->other&~Y)&(~(U)0<<start);
 while(cand){
  U b=cand&-cand;cand^=b;int j=__builtin_ctzll(b);
  U Z=X&~c->bad[j];int mz=mass(Z,c->wx);
  if(mz<c->threshold)continue;
  U closed=Y|b,rest=c->other&~closed;int canonical=1;
  while(rest){U d=rest&-rest;rest^=d;int k=__builtin_ctzll(d);
   if(!(Z&c->bad[k])){if(k<j){canonical=0;break;}closed|=d;}}
  if(!canonical || mz+mass(closed|cand,c->wy)+c->pinmass<=8008)continue;
  walk(c,Z,closed,j+1,mz,mass(closed,c->wy));
 }
}
void census(int n,int m,U*bad,int*w,int*v,int rev,int pm,U*out,int cap,U*stats){
 Ctx*c=calloc(1,sizeof(Ctx));c->n=n;c->m=m;c->rev=rev;c->cap=cap;c->out=out;
 c->all=((U)1<<n)-1;c->other=((U)1<<m)-1;c->pinmass=pm;c->threshold=(8010-pm)/2;
 memcpy(c->w,w,4*n);memcpy(c->v,v,4*m);memcpy(c->bad,bad,8*m);
 for(int b=0;b<4;b++)for(int x=1;x<65536;x++){int j=16*b+__builtin_ctz(x);
  c->wx[b][x]=c->wx[b][x&(x-1)]+(j<n?c->w[j]:0);
  c->wy[b][x]=c->wy[b][x&(x-1)]+(j<m?c->v[j]:0);}
 U init=0;for(int j=0;j<m;j++)if(!bad[j])init|=(U)1<<j;
 walk(c,c->all,init,0,mass(c->all,c->wx),mass(init,c->wy));
 stats[0]=c->nodes;stats[1]=c->nr;free(c);
}
static U hm[6],low[1024],seven[1024];
void init(void){
 for(int i=0;i<65536;i++){int k=__builtin_popcount(i);
  if(k<=6)low[i>>6]|=(U)1<<(i&63);
  if(k==7)seven[i>>6]|=(U)1<<(i&63);}
 for(int j=0;j<6;j++)for(int i=0;i<64;i++)if(!(i>>j&1))hm[j]|=(U)1<<i;
}
void batch(int N,int count,U*rect,int*L,int*R,uint8_t*pins,int*w,
           int*ids7,int ns,uint16_t*orders,int no,int*upper,int*used){
 for(int t=0;t<count;t++){
  uint8_t ok[512];memcpy(ok,pins,N);
  for(int side=0;side<2;side++){
   U z=rect[2*t+side];int *ids=side?R:L;
   while(z){ok[ids[__builtin_ctzll(z)]]=1;z&=z-1;}
  }
  int lowSum=0,cnt[512]={0};int best=1000000;
  for(int h=0;h<no;h++){
   uint16_t *idx=orders+(h/2)*65536;int flip=(h&1)?65535:0;
   U a[1024];
   for(int g=0;g<1024;g++){
    U z=0;for(int j=0;j<64;j++)z|=(U)ok[idx[(64*g+j)^flip]]<<j;
    for(int j=0;j<6;j++){int d=1<<j;z=((z|(z>>d))&hm[j])|((z&(z<<d))&~hm[j]);}
    a[g]=z;
   }
   for(int j=0;j<10;j++){int d=1<<j;
    for(int k=0;k<1024;k+=2*d)for(int l=0;l<d;l++){
     U u=a[k+l],v=a[k+l+d];a[k+l]=u|v;a[k+l+d]=u&v;}}
   for(int k=0;k<1024;k++){
    lowSum+=__builtin_popcountll(a[k]&low[k]);
    U z=a[k]&seven[k];while(z){cnt[idx[64*k+__builtin_ctzll(z)]]++;z&=z-1;}
   }
   int den=h+1,num=10*lowSum-80080*den;
   for(int j=0;j<ns;j++){int i=ids7[j],v=10*cnt[i]-3*den*w[i];if(v>0)num+=v;}
   int u=num>=0?num/den:-((-num+den-1)/den);
   if(u<best)best=u;
   used[t]=den;
   if(best<=0)break;
  }
  upper[t]=best;
 }
}
'''
def run(lib):
    start=monotonic()
    pw=[1]
    for _ in range(15):
        u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={a:i for i,a in enumerate(pw[:-1])}
    pm=np.array([[b if not x else b^pw[(e+(1<<f)*lg[x])%15] for x in range(16)]
                 for f in range(4) for e in range(15) for b in range(16)],dtype=np.int32)
    tab=[]
    for off in (0,8):
        v=np.zeros((256,960),dtype=np.uint16)
        for t in range(1,256):v[t]=v[t&(t-1)]|(1<<pm[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    def img(s):return tab[0][s&255]|tab[1][s>>8]
    oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(img(s)[:240]);oid[o]=len(w);reps.append(s);w.append(len(o))
    n=len(w);assert n<=512
    w=np.array(w,dtype=np.int32);rk=np.array([s.bit_count() for s in reps])
    seven=np.flatnonzero(rk==7).astype(np.int32)
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    comp=np.zeros((n,n),dtype=bool)
    for i,s in enumerate(reps):
        comp[i,oid[sub(s)]]=True;comp[i,oid[s|sub(65535^s)]]=True
    assert np.array_equal(comp,comp.T)
    normal=[i for i,s in enumerate(reps) if int(img(s).min())==s]
    rng=np.random.default_rng(20261202)
    orders=[]
    for q in range(32):
        p=np.arange(16) if not q else rng.permutation(16)
        y=np.zeros(65536,dtype=np.uint16)
        for j in range(16):y[1<<j:2<<j]=y[:1<<j]|(1<<int(p[j]))
        orders.append(oid[y])
    orders=np.array(orders,dtype=np.uint16)
    def ptr(x):return ct.c_void_p(x.ctypes.data)
    I=ct.c_int;P=ct.c_void_p
    lib.census.argtypes=[I,I,P,P,P,I,I,P,I,P];lib.census.restype=None
    lib.batch.argtypes=[I,I,P,P,P,P,P,P,I,P,I,P,P];lib.batch.restype=None
    lib.init()
    def solve(lo,hi,pins):
        forbid=comp[pins].any(axis=0) if pins else np.zeros(n,dtype=bool)
        L=np.flatnonzero((rk==lo)&~forbid).astype(np.int32)
        R=np.flatnonzero((rk==hi)&~forbid).astype(np.int32)
        pm=int(w[pins].sum()) if pins else 0
        pinvec=np.zeros(n,dtype=np.uint8);pinvec[pins]=1
        stats=Counter();worst=None
        for rev in (0,1):
            A,B=(L,R) if not rev else (R,L)
            assert max(len(A),len(B))<64
            bad=np.array([sum(1<<int(k) for k in np.flatnonzero(comp[j,A])) for j in B],
                         dtype=np.uint64)
            cap=100000;stat=np.zeros(2,dtype=np.uint64)
            while True:
                out=np.empty((cap,2),dtype=np.uint64)
                lib.census(len(A),len(B),ptr(bad),ptr(w[A]),ptr(w[B]),rev,pm,
                           ptr(out),cap,ptr(stat))
                nn=int(stat[1])
                if nn<=cap:break
                cap=nn
            out=out[:nn]
            stats['rectangles']+=nn
            if not pins:
                pure=np.any(out==0,axis=1)
                stats['pure']+=int(pure.sum())
                out=out[~pure].copy()
            if not len(out):continue
            u=np.zeros(len(out),dtype=np.int32);r=u.copy()
            lib.batch(n,len(out),ptr(out),ptr(A),ptr(B),ptr(pinvec),ptr(w),
                      ptr(seven),len(seven),ptr(orders),2*len(orders),ptr(u),ptr(r))
            stats['certified']+=int((u<=0).sum())
            stats['unresolved']+=int((u>0).sum())
            stats['certified first order']+=int((r==1).sum())
            j=int(np.argmax(u));x,y=map(int,out[j])
            ids=pins+[int(i) for t,i in enumerate(A) if x>>t&1]+[
                int(i) for t,i in enumerate(B) if y>>t&1]
            if worst is None or u[j]>worst[0]:
                worst=(int(u[j]),int(w[ids].sum()),[hex(reps[i]) for i in ids])
            for j in np.flatnonzero(u>0):
                x,y=map(int,out[j])
                ids=pins+[int(i) for t,i in enumerate(A) if x>>t&1]+[
                    int(i) for t,i in enumerate(B) if y>>t&1]
                F=np.flatnonzero(np.isin(oid,ids))
                assert all(comp[i,ids].sum()==1 for i in ids)
                h7=sum(int(w[i]) for i in seven if len(np.unique(F&reps[i]))==128)
                if 10*(len(F)-8008)<=3*h7:continue
                h8=sum(int(w[i]) for i in np.flatnonzero(rk==8)
                       if len(np.unique(F&reps[i]))==256)
                if h8==0:
                    print('POSITIVE SECTION',len(F),h7,h8,10*(len(F)-8008)-3*h7,
                          [hex(reps[i]) for i in ids],flush=True)
                    raise ArithmeticError
        return stats,worst
    for lo,hi in [(7,8),(6,8),(7,9),(5,8),(6,9)]:
        st,wo=solve(lo,hi,[])
        print('two ranks',lo,hi,dict(st),'worst mixed upper,size',
              None if wo is None else wo[:2],'seconds',round(monotonic()-start,2),flush=True)
    # Turn 5 found exactly one width-surviving endpoint pair for [5,8].
    # Therefore a positive family with those endpoints has exactly
    # these two endpoint orbits; all remaining choices are at ranks 6,7.
    st,wo=solve(6,7,[int(oid[0x16a]),int(oid[0xff])])
    print('exact endpoints 5,8',dict(st),'worst upper,size',
          None if wo is None else wo[:2],flush=True)
    for lo,hi,other in [(7,8,6),(7,8,9),(7,9,8),(6,8,7)]:
        total=Counter();worst=None;done=0
        pins=[i for i in normal if rk[i]==other]
        for i in pins:
            if monotonic()-start>242:break
            st,wo=solve(lo,hi,[i]);total.update(st);done+=1
            if wo is not None and (worst is None or wo[0]>worst[0]):worst=wo
        print('variable ranks',lo,hi,'one pin rank',other,'pins completed',done,'of',len(pins),
              dict(total),'worst upper,size',None if worst is None else worst[:2],
              'seconds',round(monotonic()-start,2),flush=True)
        if done<len(pins):break
with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'rect.c';so=Path(d)/'rect.so';c.write_text(C)
    subprocess.run(['cc','-O3','-march=native','-std=c11','-shared','-fPIC',
                    str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```
