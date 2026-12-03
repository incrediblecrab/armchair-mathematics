```python
from itertools import product
from pathlib import Path
import tempfile, subprocess, shutil
import numpy as np

def canon(w):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in w)
def bits(n):
    n=int(n)
    while n:
        x=n&-n
        yield x.bit_length()-1
        n-=x
def cm(cs):
    m=0
    for c in cs: m|=1<<c
    return m

aw=list(product(range(4),repeat=5))
W=[w for w in aw if w==canon(w)]
P=[w for w in W if len(set(w))==3 and all(w[i-1]!=w[i] for i in range(5))]
prof=[(w,0) for w in W]+[(w,t) for w in P for t in (1,2)]
ix={z:i for i,z in enumerate(prof)}
seeds=[int(h,16) for h in """007b044001500000 01fb001001500000 057f800001fc0000 067a006001500000 075a84e001305080 155cccc801926480 157cc80001d80000 15f8080eda002400 15f9111001db0000 15fa808488005080 1ff8023000500000 1ff8028000b43000 1ff8028280003000 1ff8080280002400""".split()]
F=set()
for k,d in product(range(5),(1,-1)):
    p=[ix[canon(tuple(w[(k+d*i)%5] for i in range(5))),t] for w,t in prof]
    F.update(sum(1<<p[i] for i in bits(s)) for s in seeds)
F=sorted(F)
shapes=[k for k in product(range(5),repeat=5) if sum(k)==5 and k==min(k[i:]+k[:i] for i in range(5))]
L,R,O,H=(0,1,2,6,5),(0,5,6,3,4),tuple(range(5)),(2,3,6)
N=[set() for _ in range(7)]
for cyc in (L,R,O,H):
    for i,v in enumerate(cyc):
        N[v].add(cyc[i-1]); N[cyc[i-1]].add(v)

def options(w):
    yield ix[canon(w),0],(15,)*5
    if canon(w) in P:
        ms=tuple((1<<w[i-1])|(1<<w[(i+1)%5]) for i in range(5))
        yield ix[canon(w),1],tuple(m|(15^cm(w)) for m in ms)
        yield ix[canon(w),2],ms
partners=(41,71)
works={p:0 for p in partners}
for c in product(range(4),repeat=7):
    if c!=canon(c) or len({c[v] for v in H})!=3:continue
    for (i,u),(j,v) in product(options(tuple(c[z] for z in L)),options(tuple(c[z] for z in R))):
        m=[cm(c[z] for z in ns) for ns in N]
        for z in H:m[z]=15
        for cyc,ms in ((L,u),(R,v)):
            for z,q in zip(cyc,ms):m[z]|=q
        if all(q.bit_count()>=3 for q in m):
            for p in partners:
                if F[p]>>j&1:works[p]|=1<<i
assert all(not (F[44]&works[p]) for p in partners)

# Transfer through the last sleeve of the exceptional left child and the
# junction in one step. The five sleeve outer vertices are *not* profiled
# or tested at the seam. Also compute the usual sleeve-only transfer in the
# same coordinates, to identify precisely the cases requiring lookbehind.
cpp=r'''
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <algorithm>
using U=uint64_t;
struct Word {int col[5],sp,id[3];} w[1024];
U tab[61][1024];
int main(){
 for(int a=0;a<1024;a++){
  auto &v=w[a]; int z=a,mask=0;
  for(int i=4;i>=0;i--){v.col[i]=1<<(z%4);mask|=v.col[i];z/=4;}
  v.sp=15^mask;
  for(int &x:v.id)if(scanf("%d",&x)!=1)return 1;
 }
 int g,n,d,k[5]; unsigned long long partner;
 while(scanf("%d%d%d%d%d%d%d%llu",&g,&d,k,k+1,k+2,k+3,k+4,&partner)==8){
  memset(tab,0,sizeof tab);
  n=g?7:5;
  int L[]={0,1,2,6,5},R[]={0,5,6,3,4},O[]={0,1,2,3,4},H[]={2,3,6};
  if(!g)for(int i=0;i<5;i++)L[i]=i;
  int adj[12]={},f[10][3],touch[1024]={},nf=0;
  auto edge=[&](int a,int b){adj[a]|=1<<b;adj[b]|=1<<a;};
  auto cycle=[&](int *a,int l){for(int j=0;j<l;j++)edge(a[j],a[(j+1)%l]);};
  if(g){cycle(O,5);cycle(H,3);cycle(R,5);}
  auto B=[&](int j){return L[(5+d*j%5)%5];};
  auto face=[&](int a,int b,int c){
   f[nf][0]=a;f[nf][1]=b;f[nf][2]=c;touch[1<<nf]=(1<<a)|(1<<b)|(1<<c);
   cycle(f[nf++],3);
  };
  int s=0;
  for(int i=0;i<5;i++){
   for(int j=0;j<k[i];j++){face(n+i,B(s),B((s+1)%5));s=(s+1)%5;}
   face(n+i,n+(i+1)%5,B(s));
  }
  for(int m=1;m<1024;m++)touch[m]=touch[m&-m]|touch[m&(m-1)];
  auto pc=[](int x){return __builtin_popcount((unsigned)x);};
  for(int code=0;code<(1<<(2*n));code++){
   int c[12],z=code;
   for(int i=n-1;i>=0;i--){c[i]=1<<(z%4);z/=4;}
   int used=0;bool canonical=true;
   for(int i=0;i<n;i++)if(!(used&c[i])){
    if(c[i]!=used+1){canonical=false;break;}used|=c[i];
   }
   if(!canonical || (g && pc(c[2]|c[3]|c[6])!=3))continue;
   auto key=[&](int *cyc){int q=0;for(int i=0;i<5;i++)q=4*q+__builtin_ctz(c[cyc[i]]);return q;};
   auto &o=w[key(O)];
   auto &r=w[g?key(R):0];
   for(int rt=0;rt<(g?3:1);rt++){
    if(g && (r.id[rt]<0 || !(partner&(U(1)<<r.id[rt]))))continue;
    int fixed[12]={};
    for(int i=0;i<n;i++)
     for(int m=adj[i]&((1<<n)-1);m;m&=m-1)fixed[i]|=c[__builtin_ctz(m)];
    if(g){
     for(int v:H)fixed[v]=15;
     for(int v:R)fixed[v]|=(rt==0?15:(rt==1?r.sp:0));
    }
    for(auto &a:w){
     for(int i=0;i<5;i++)c[n+i]=a.col[i];
     int seen[12],rain=0,base=0;
     for(int i=0;i<n+5;i++){
      seen[i]=fixed[i];
      for(int m=(i<n?adj[i]&~((1<<n)-1):adj[i]);m;m&=m-1)
       seen[i]|=c[__builtin_ctz(m)];
      if(i>=5 && i<n && pc(seen[i])<3)base|=1<<i;
     }
     for(int j=0;j<10;j++)if(pc(c[f[j][0]]|c[f[j][1]]|c[f[j][2]])==3)rain|=1<<j;
     int out[3]={},old[3]={};
     for(int i=0;i<5;i++){
      if(pc(seen[i])<3){out[0]|=1<<i;if(!(seen[i]&o.sp))out[1]|=1<<i;}
      if(pc(seen[n+i])<3)old[2]|=1<<(n+i);
      if(pc(seen[n+i]|a.sp)<3)old[1]|=1<<(n+i);
     }
     for(int m=rain;;m=(m-1)&rain){
      int u=~touch[m];
      if(!(base&u)){
       U result=0;
       for(int t=0;t<3;t++)if(o.id[t]>=0 && !(out[t]&u))result|=U(1)<<o.id[t];
       for(int t=0;t<3;t++)if(a.id[t]>=0 && !(old[t]&u))tab[a.id[t]][m]|=result;
      }
      if(!m)break;
     }
    }
   }
  }
  if(fwrite(tab,sizeof tab,1,stdout)!=1)return 2;
 }
}
'''
runs=[]
for ki,d in ((1,-1),(2,1)):
    for p in (None,*partners):
        runs.append((ki,d,p))
rows=[[ix.get((canon(w),t),-1) for t in (0,1,2)] for w in aw]
rows.extend([int(p is not None),d,*shapes[ki],0 if p is None else F[p]] for ki,d,p in runs)
with tempfile.TemporaryDirectory() as td:
    src=Path(td)/"look.cpp";exe=Path(td)/"look"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++11",str(src),"-o",str(exe)],check=True)
    data="\n".join(" ".join(map(str,row)) for row in rows).encode()
    ret=subprocess.run([str(exe)],input=data,stdout=subprocess.PIPE,check=True)
T=dict(zip(runs,np.frombuffer(ret.stdout,np.uint64).reshape(-1,61,1024)))
fin=(1<<51)-1
for ki,d,p in runs:
    if p is None:continue
    critical=rescued=contain=0
    minfin=52; worst=None
    for fi,f in enumerate(F):
        take=list(bits(f))
        raw=np.bitwise_or.reduce(T[ki,d,None][take],axis=0)
        joint=np.bitwise_or.reduce(T[ki,d,p][take],axis=0)
        ms=np.flatnonzero(((raw&np.uint64(F[44]))==np.uint64(F[44]))&
                          ((raw&np.uint64(works[p]))==0))
        critical+=len(ms)
        for m in ms:
            q=int(joint[m])
            ct=(q&fin).bit_count()
            rescued+=ct>0
            contain+=any((q&h)==h for h in F)
            if ct<minfin:
                minfin=ct;worst=(fi,int(m),f"{q:016x}")
    print("shape",shapes[ki],"orientation",d,"opposite index",p,
          "critical",critical,"rescued",rescued,"contain a frontier",contain,
          "minimum finished",minfin,"example at minimum",worst)
```
