```python
from pathlib import Path
import ctypes as ct, gzip, pickle, shutil, subprocess, sys, time
import numpy as np

work = Path("hive7q4-vmdzq6l3").resolve()
sys.path.insert(0,str(work))
import screen as s

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using namespace std;
constexpr unsigned P=65521;
int R[63][15], h[15][6], iv[P];
U odd[32768], halfv[32768], hm[15], e[15], o[15], support[256];
int ns;
unordered_set<U> certkeys, seen;
FILE *cf;
unsigned long long stats[6];
int countb(U t){return __builtin_popcountll(t);}
int first(U t){return __builtin_ctzll(t);}
extern "C" void init(const int8_t* r,const int32_t* hex,const U* ov,
                     const U* hv,const U* sc,int n,const char* fn){
  cf=fopen(fn,"a");
  if(!cf)abort();
  for(int j=0;j<63;j++) for(int i=0;i<15;i++)R[j][i]=r[15*j+i];
  for(int i=0;i<15;i++)for(int k=0;k<6;k++){
    h[i][k]=hex[6*i+k]; U v=U(1)<<h[i][k];
    hm[i]|=v;
    (k%2?o[i]:e[i])|=v;
  }
  copy(ov,ov+32768,odd);copy(hv,hv+32768,halfv);
  ns=n;copy(sc,sc+n,support);
  iv[1]=1;for(unsigned i=2;i<P;i++)iv[i]=P-unsigned(uint64_t(P/i)*iv[P%i]%P);
}
bool rank15(U t){
  if(countb(t)<15)return false;
  for(int i=0;i<ns;i++)if(!(support[i]&t))return false;
  unsigned basis[15][15], pivot=0;
  U tmp=t;
  while(tmp){
    int j=first(tmp);tmp&=tmp-1;
    unsigned w[15];for(int c=0;c<15;c++)w[c]=(R[j][c]+int(P))%P;
    for(int i=0;i<15;i++)if(w[i]){
      unsigned f=w[i];
      if(!(pivot>>i&1)){
        pivot|=1u<<i;
        for(int k=i+1;k<15;k++)basis[i][k]=(w[k]*iv[f])%P;
        break;
      }
      for(int k=i+1;k<15;k++)if(basis[i][k])
        w[k]=(w[k]+P-(f*basis[i][k])%P)%P;
    }
    if(pivot==32767)return true;
    if(countb(pivot)+countb(tmp)<15)break;
  }
  // With unprocessed rows the rank bound above itself is a certificate.
  // Complete elimination here so that the saved witness covers all of t.
  while(tmp){
    int j=first(tmp);tmp&=tmp-1;
    unsigned w[15];for(int c=0;c<15;c++)w[c]=(R[j][c]+int(P))%P;
    for(int i=0;i<15;i++)if(w[i]){
      unsigned f=w[i];
      if(!(pivot>>i&1)){
        pivot|=1u<<i;
        for(int k=i+1;k<15;k++)basis[i][k]=(w[k]*iv[f])%P;
        break;
      }
      for(int k=i+1;k<15;k++)if(basis[i][k])
        w[k]=(w[k]+P-(f*basis[i][k])%P)%P;
    }
  }
  unsigned z[15]={};z[first(32767^pivot)]=1;
  for(int i=14;i>=0;i--)if(pivot>>i&1){
    uint64_t sum=0;for(int k=i+1;k<15;k++)sum+=uint64_t(basis[i][k])*z[k];
    z[i]=(P-sum%P)%P;
  }
  U Z=0;
  for(int j=0;j<63;j++){
    int sum=0;for(int i=0;i<15;i++)sum+=R[j][i]*int(z[i]);
    if(sum%int(P)==0)Z|=U(1)<<j;
  }
  if(t&~Z)abort();
  if(certkeys.insert(Z).second){
    fprintf(cf,"%llu",(unsigned long long)Z);
    for(auto x:z)fprintf(cf," %u",x);
    fputc('\n',cf);
  }
  return false;
}
bool visit(U t,int diff,U *terminal,bool root){
  if(!root&&!seen.insert(t).second)return false;
  stats[2]++;
  if(!rank15(t))return false;
  if(root)stats[1]++;
  int best=4,score=-1;U opt[3]={};
  for(int i=0;i<15;i++){
    U w=t&hm[i];
    if(!(w&e[i])||!(w&o[i]))continue;
    U keep[3]={w&e[i],w&o[i],0};
    int n=2;
    if(!(diff>>i&1)){
      U paired=0;
      for(int k=0;k<3;k++){
        U pair=(U(1)<<h[i][k])|(U(1)<<h[i][k+3]);
        if((w&pair)==pair)paired|=pair;
      }
      if(paired==w)continue;
      if(paired)keep[n++]=paired;
    }
    U rm[3];int nr=0,minrm=7,total=0;
    for(int k=0;k<n;k++){
      bool sub=false;
      for(int l=0;l<n;l++)if(l!=k&&!(keep[k]&~keep[l]))sub=true;
      if(!sub){rm[nr++]=w^keep[k];int c=countb(w^keep[k]);minrm=min(minrm,c);total+=c;}
    }
    int sc=minrm*30+total;
    if(nr<best||(nr==best&&sc>score)){
      best=nr;score=sc;copy(rm,rm+nr,opt);
    }
  }
  if(best==4){*terminal=t;return true;}
  for(int k=0;k<best;k++)if(visit(t^opt[k],diff,terminal,false))return true;
  return false;
}
extern "C" int batch(int a,const int32_t* bs,int n,const int32_t* da,
                     const int32_t* db,int32_t* out,U* leaves){
  int nok=0;
  for(int i=0;i<n;i++){
    int b=bs[i];
    U t=(~odd[a])&(~(halfv[a]^odd[b]))&((U(1)<<63)-1);
    stats[0]++;
    if(countb(t)<15)continue;
    bool cheap=false;
    for(int k=0;k<ns;k++)if(!(support[k]&t)){cheap=true;break;}
    if(cheap)continue;
    int diff=da[0]|(da[1]^db[b]);
    seen.clear();
    if(visit(t,diff,leaves+nok,true))out[nok++]=b;
  }
  fflush(cf);
  return nok;
}
extern "C" void counters(unsigned long long* out){copy(stats,stats+6,out);}
'''
(work/"lift.cpp").write_text(cpp)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "C++ compiler unavailable"
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(work/"lift.cpp"),
                "-o",str(work/"lift.so")],check=True)
driver = r'''
from pathlib import Path
import ctypes as ct, gzip, pickle, time, sys
import numpy as np
import screen as s
work=s.work
def packs(ar):
    b=np.packbits(ar,axis=1,bitorder="little")
    assert b.shape[1]==8
    return np.ascontiguousarray(b).view("<u8").ravel()
def pack15(ar):
    b=np.packbits(ar,axis=1,bitorder="little")
    return np.ascontiguousarray(b).view("<u2").ravel().astype(np.int32)
lib=ct.CDLL(str(work/"lift.so"))
ptr=ct.c_void_p
lib.init.argtypes=[ptr,ptr,ptr,ptr,ptr,ct.c_int,ct.c_char_p]
lib.batch.argtypes=[ct.c_int,ptr,ct.c_int,ptr,ptr,ptr,ptr]
lib.counters.argtypes=[ptr]
with gzip.open(work/"parity.pkl.gz","rb") as f: done,_,L,_rw=pickle.load(f)
del _rw
assert done==len(s.reps)
order=sorted(L)
ov,hv=packs(s.Y%2),packs((s.Y//2)%2)
dd=s.Y[:,[h[0] for h in s.hexes]]-s.Y[:,[h[3] for h in s.hexes]]
do,dh=pack15(dd%2),pack15((dd//2)%2)
S=packs(s.Y!=0)
lookup={}
for z in range(1,32768):lookup.setdefault(int(S[z]),z)
small=sorted(lookup,key=lambda t:(t.bit_count(),t))[:192]
with (work/"binary-certs.txt").open("w") as f:
    for t in small:print(s.ALL^t,lookup[t],file=f)
sm=np.array(small,dtype=np.uint64)
hx=np.array(s.hexes,dtype=np.int32)
arg=lambda x:x.ctypes.data
lib.init(arg(s.R),arg(hx),arg(ov),arg(hv),arg(sm),len(sm),str(work/"modular-certs.txt").encode())
checkpoint=work/"lifts.pkl.gz"
if checkpoint.exists():
    with gzip.open(checkpoint,"rb") as f: idx,ok,old=pickle.load(f)
else:idx,ok,old=0,{},np.zeros(6,dtype=np.uint64)
out=np.zeros(32768,dtype=np.int32); term=np.zeros(32768,dtype=np.uint64)
start=time.monotonic()
while idx<len(order):
    a=order[idx]
    stab=s.images[s.images[:,a]==a]
    m=stab.min(axis=0)
    bs=np.flatnonzero((m==s.V)&((stab^a).min(axis=0)>=s.V)).astype(np.int32)
    da=np.array([do[a],dh[a]],dtype=np.int32)
    n=lib.batch(a,arg(bs),len(bs),arg(da),arg(do),arg(out),arg(term))
    if n:ok[a]=(out[:n].copy(),term[:n].copy())
    idx+=1
    if time.monotonic()-start>200:break
now=np.zeros(6,dtype=np.uint64)
lib.counters(arg(now))
with gzip.open(checkpoint,"wb",compresslevel=2) as f:pickle.dump((idx,ok,old+now),f,protocol=5)
print("parity reps lifted",idx,"/",len(order),"q4 orbits examined, root rank 15, rank calls:",(old+now)[:3].tolist())
print("after balances, q4 orbits:",sum(len(bs) for bs,_ in ok.values()),"from parity masks:",len(ok),
      "elapsed",round(time.monotonic()-start,1),flush=True)
'''
(work/"driver.py").write_text(driver)
exec(compile(driver,str(work/"driver.py"),"exec"),{"__name__":"__main__"})
```
