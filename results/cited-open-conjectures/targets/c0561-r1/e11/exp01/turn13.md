```python
import ctypes as ct
import subprocess, tempfile
from pathlib import Path
from time import monotonic
import numpy as np

# Cover three occupied ranks. Name the outer rank having fewer SELECTED
# orbits A (break ties either way), and pin an orbit q of the other
# outer rank B. Enumerate the exact selection P on A. The remaining
# problem has only two variable ranks. Test a whole universe by shifting
# it, BEFORE branching on any of its conflicts.
src=r'''
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <chrono>
using U=uint64_t;
struct Engine {
 int n,*w,*r,ns,*sev,*id[3],len[3]; U *cf;
 uint16_t *idx;
 int wt[3][4][65536];
 U low[1024]={},seven[1024]={},half[6]={};
 U cnt[12]={};
 int limit; bool expired=false; int remaining=0, worst=0;
 std::chrono::steady_clock::time_point start;
 static int pc(U x){return __builtin_popcountll(x);}
 static int bit(U x){return __builtin_ctzll(x);}
 int mass(int g,U x){
  return wt[g][0][x&65535]+wt[g][1][(x>>16)&65535]+
         wt[g][2][(x>>32)&65535]+wt[g][3][x>>48];
 }
 U conflict(int g,int i,int h){return cf[3*id[g][i]+h];}
 bool stop(){
  if(((cnt[0]+cnt[1])&1023)==0 &&
     std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>limit)
     expired=true;
  return expired;
 }
 // Post-shift seven-orbit occupancy averaged over the affine group.
 // Both E and complement(E) here mean envelopes; for flip=1 use the
 // POINTWISE set-complement image, which has identical shattered sets.
 int bound(U A,U B,U M,int orders=1){
  uint8_t ok[512]={}; U v[]={A,B,M};
  for(int g=0;g<3;g++)while(v[g]){
   int j=bit(v[g]);v[g]&=v[g]-1;ok[id[g][j]]=1;}
  int ls=0,c[512]={},best=1000000;
  for(int h=0;h<orders;h++){
   uint16_t *ids=idx+(h/2)*65536;int flip=(h&1)?65535:0;
   U z[1024];
   for(int k=0;k<1024;k++){
    U a=0;for(int j=0;j<64;j++)a|=(U)ok[ids[(64*k+j)^flip]]<<j;
    for(int j=0;j<6;j++){int d=1<<j;a=((a|(a>>d))&half[j])|((a&(a<<d))&~half[j]);}
    z[k]=a;
   }
   for(int j=0;j<10;j++){int d=1<<j;
    for(int k=0;k<1024;k+=2*d)for(int t=0;t<d;t++){
     U a=z[k+t],b=z[k+t+d];z[k+t]=a|b;z[k+t+d]=a&b;}}
   for(int k=0;k<1024;k++){
    ls+=pc(z[k]&low[k]);
    U a=z[k]&seven[k];while(a){c[ids[64*k+bit(a)]]++;a&=a-1;}
   }
   int den=h+1,num=10*ls-80080*den;
   for(int j=0;j<ns;j++){int i=sev[j];num+=std::max(0,10*c[i]-3*den*w[i]);}
   int u=num>=0?num/den:-((-num+den-1)/den);
   best=std::min(best,u);if(best<=0)break;
  }
  return best;
 }
 // P is exact, B must contain q, and B has at least |P| orbits.
 // BM and MM contain the pins already decided on these two ranks.
 void two(U P,U B,U M,U BM,U MM,int mp){
  cnt[1]++;if(stop())return;
  if(pc(B)<pc(P)||mp+mass(1,B)+mass(2,M)<=8008){cnt[2]++;return;}
  if(bound(P,B,M)<=0){cnt[3]++;return;}
  // Branch on the orbit destroying the greatest incompatible mass.
  int best=-1,bg=0,bi=0;
  U dom[]={0,B,M},pins[]={0,BM,MM};
  for(int g=1;g<=2;g++){
   int h=3-g;U x=dom[g]&~pins[g];
   while(x){int i=bit(x);x&=x-1;
    U z=conflict(g,i,h)&dom[h];if(!z)continue;
    int score=mass(h,z)+w[id[g][i]];
    if(score>best){best=score;bi=i;bg=g;}}
  }
  if(best<0){
   int u=bound(P,B,M,32);
   if(u<=0){cnt[4]++;return;}
   cnt[5]++;worst=std::max(worst,u);return;
  }
  U a=(U)1<<bi;
  if(bg==1){
   two(P,B&~a,M,BM,MM,mp);
   two(P,B,M&~conflict(1,bi,2),BM|a,MM,mp);
  }else{
   two(P,B,M&~a,BM,MM,mp);
   two(P,B&~conflict(2,bi,1),M,BM,MM|a,mp);
  }
 }
 void grow(U P,U left,U B,U M,U q,int mp){
  cnt[0]++;if(stop())return;
  int p=pc(P),b=pc(B);if(b<p)return;
  // Upper bound even allowing later additions to P, which can only
  // decrease B and M. Each added orbit weighs at most the group order.
  int gross=mp+mass(1,B)+mass(2,M);
  if(gross+std::min(mass(0,left),240*(b-p))<=8008){cnt[6]++;return;}
  if(P && gross>8008)two(P,B,M,q,0,mp);
  if(p==b)return;
  while(left&&!expired){
   int i=bit(left);U a=(U)1<<i;left^=a;
   grow(P|a,left,B&~conflict(0,i,1),M&~conflict(0,i,2),q,mp+w[id[0][i]]);
  }
 }
};
extern "C" void calc(int n,int*w,int*r,uint16_t*idx,int*sev,int ns,
 int *ids,int*lens,U*cf,U*qs,U*allowed,int budget,U*stat){
 Engine *e=new Engine();e->n=n;e->w=w;e->r=r;e->idx=idx;e->sev=sev;e->ns=ns;
 e->cf=cf;e->limit=budget;e->start=std::chrono::steady_clock::now();
 for(int g=0;g<3;g++){e->id[g]=ids+64*g;e->len[g]=lens[g];
  for(int b=0;b<4;b++)for(int x=1;x<65536;x++){int j=16*b+__builtin_ctz(x);
   e->wt[g][b][x]=e->wt[g][b][x&(x-1)]+(j<lens[g]?w[e->id[g][j]]:0);}}
 for(int i=0;i<65536;i++){int k=__builtin_popcount(i);
  if(k<=6)e->low[i>>6]|=(U)1<<(i&63);if(k==7)e->seven[i>>6]|=(U)1<<(i&63);}
 for(int j=0;j<6;j++)for(int i=0;i<64;i++)if(!(i>>j&1))e->half[j]|=(U)1<<i;
 U mask[3];for(int g=0;g<3;g++)mask[g]=((U)1<<lens[g])-1;
 U rem=*qs;
 while(rem&&!e->expired){
  int i=e->bit(rem);U q=(U)1<<i;rem^=q;
  e->grow(0,mask[0]&~e->conflict(1,i,0),allowed[i],
          mask[2]&~e->conflict(1,i,2),q,0);
  if(!e->expired)e->cnt[7]++;
 }
 memcpy(stat,e->cnt,8*12);stat[8]=e->expired;stat[9]=e->worst;delete e;
}
'''
def run(lib):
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
            o=np.unique(img(s)[:240])
            oid[o]=len(w);reps.append(s);w.append(len(o))
    n=len(w);assert n<=512
    w=np.array(w,dtype=np.int32);rk=np.array([s.bit_count() for s in reps],dtype=np.int32)
    sev=np.flatnonzero(rk==7).astype(np.int32)
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    comp=np.zeros((n,n),dtype=bool)
    for i,s in enumerate(reps):
        comp[i,oid[sub(s)]]=True;comp[i,oid[s|sub(65535^s)]]=True
    assert np.array_equal(comp,comp.T)
    canon=np.array([int(oid[img(s).min()]) for s in reps])
    rng=np.random.default_rng(16);orders=[]
    for t in range(16):
        p=np.arange(16) if not t else rng.permutation(16)
        y=np.zeros(65536,dtype=np.uint16)
        for j in range(16):y[1<<j:2<<j]=y[:1<<j]|(1<<int(p[j]))
        orders.append(oid[y])
    orders=np.array(orders,dtype=np.uint16)
    I=ct.c_int;P=ct.c_void_p
    lib.calc.argtypes=[I,P,P,P,P,I,P,P,P,P,P,I,P];lib.calc.restype=None
    def ptr(a):return ct.c_void_p(a.ctypes.data)
    start=monotonic()
    for a,b,k in [(6,8,7),(8,6,7),(7,9,8),(9,7,8)]:
        ids=np.zeros((3,64),dtype=np.int32);lens=np.zeros(3,dtype=np.int32)
        cf=np.zeros((n,3),dtype=np.uint64)
        for g,rank in enumerate((a,b,k)):
            L=np.flatnonzero(rk==rank);lens[g]=len(L);ids[g,:len(L)]=L
            for i in range(n):
                cf[i,g]=sum(1<<j for j in range(len(L)) if comp[i,L[j]])
        B=ids[1,:lens[1]]
        # Choose q with globally least normalizer image among B-members,
        # then normalize q itself. B-orbits with smaller image are absent.
        qs=np.array([sum(1<<j for j,i in enumerate(B) if canon[i]==i)],dtype=np.uint64)
        allowed=np.array([sum(1<<j for j,u in enumerate(B) if canon[u]>=i)
                          for i in B],dtype=np.uint64)
        st=np.zeros(12,dtype=np.uint64);t=monotonic()
        lib.calc(n,ptr(w),ptr(rk),ptr(orders),ptr(sev),len(sev),ptr(ids),ptr(lens),ptr(cf),
                 ptr(qs),ptr(allowed),56,ptr(st))
        print('smaller endpoint / pinned endpoint / middle',a,b,k,
              'grow,two,size-prune,first-shift,extra-shifts,unresolved,subtree-size-prune',
              st[:7].tolist(),'completed pins',int(st[7]),'of',int(qs[0]).bit_count(),
              'timeout',bool(st[8]),'worst unresolved upper',int(st[9]),
              'seconds',round(monotonic()-t,2),flush=True)
    print('elapsed',round(monotonic()-start,2))
with tempfile.TemporaryDirectory() as d:
    c=Path(d)/'tri.cpp';so=Path(d)/'tri.so';c.write_text(src)
    subprocess.run(['c++','-O3','-march=native','-std=c++17','-shared','-fPIC',
                    str(c),'-o',str(so)],check=True)
    run(ct.CDLL(str(so)))
```
