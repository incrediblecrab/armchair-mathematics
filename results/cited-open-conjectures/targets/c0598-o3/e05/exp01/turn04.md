```python
import ctypes as ct
import itertools as it
import os, shutil, subprocess, tempfile, time
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="vacancy4_"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <cstring>
using namespace std;
using U=uint64_t;
using R=array<U,9>;
static int proj[512][512], F1[1024], F2[64][16], idx[9][9][9];
static unsigned F5[1024];
static vector<array<int,3>> triples[10];
static int pop(int x){return __builtin_popcount((unsigned)x);}
static int pc(int m,const unsigned short* a){
 int k=0,h=0;
 for(int i=0;i<9;i++)if(m>>i&1)
  for(int j=i+1;j<9;j++)if(m>>j&1)h|=((a[i]>>j)&1)<<k++;
 return h;
}
extern "C" void init(){
 for(int m=0;m<512;m++)for(int t=0;t<512;t++){
  int j=0,v=0;for(int i=0;i<9;i++)if(m>>i&1)v|=((t>>i)&1)<<j++;
  proj[m][t]=v;
 }
 array<int,6> p={0,1,2,3,4,5};
 do{
  unsigned short a[9]={};for(int i=1;i<6;i++){
   a[p[i-1]]|=1<<p[i];a[p[i]]|=1<<p[i-1];
  }
  F5[pc(31,a)]|=1u<<(a[5]&31);
  if(a[4]&32)F2[pc(15,a)][a[4]&15]|=1<<(a[5]&15);
 }while(next_permutation(p.begin(),p.end()));
 for(int b:{8,9})for(int i=0;i<b;i++)for(int j=i;j<b;j++)
  for(int k=j;k<b;k++)triples[b].push_back({i,j,k});
}
static void put(R& r,int i){r[i>>6]|=U(1)<<(i&63);}
static bool get(const R& r,int i){return (r[i>>6]>>(i&63))&1;}
extern "C" int solve(int b,const unsigned short* a,const unsigned char* ok,
 const unsigned char* mark,const unsigned short* pinmark,const unsigned char* cap,
 unsigned char* out){
 int lim=1<<b;
 vector<int> t; for(int x=0;x<lim;x++)if(ok[x])t.push_back(x);
 vector<pair<int,int>> qs;
 for(int q=0;q<lim;q++){
  if(pop(q)==5){
   auto f=F5[pc(q,a)];if(!f)continue;
   t.erase(remove_if(t.begin(),t.end(),[&](int x){
    return (f>>proj[q][x])&1u;}),t.end());
  }else if(pop(q)==4)qs.emplace_back(q,pc(q,a));
 }
 int n=b+(int)t.size(),w=(n+63)/64;
 R full={};for(int v=0;v<n;v++)put(full,v);
 vector<R> B(n);
 for(int i=0;i<b;i++){B[i][0]=a[i]|1<<i;}
 for(int j=0;j<(int)t.size();j++){
  int v=b+j;B[v]=full;
  B[v][0]=(B[v][0]&~U(lim-1))|t[j];
  for(int i=0;i<b;i++)if(t[j]>>i&1)put(B[i],v);
 }
 for(auto [q,h]:qs){
  int any=0;for(int z:F2[h])any|=z;if(!any)continue;
  R cls[16]={},ban[16]={};
  for(int j=0;j<(int)t.size();j++)put(cls[proj[q][t[j]]],b+j);
  for(int z=0;z<16;z++)for(int v=F2[h][z];v;v&=v-1){
   auto& m=cls[__builtin_ctz(v)];for(int k=0;k<w;k++)ban[z][k]|=m[k];
  }
  for(int j=0;j<(int)t.size();j++){
   auto& row=B[b+j];auto& no=ban[proj[q][t[j]]];
   for(int k=0;k<w;k++)row[k]&=~no[k];
  }
 }
 for(int i=b;i<n;i++)put(B[i],i);
 auto &cs=triples[b];int s=cs.size(),old=0;
 vector<int> parent(s,-1);
 int ix[9][9][9]={};
 int vac[4]={};
 vector<R>L(s),P(s),V(s);
 for(int i=0;i<s;i++){
  auto [x,y,z]=cs[i];ix[x][y][z]=i;
  for(int k=0;k<w;k++)L[i][k]=full[k]&~(B[x][k]|B[y][k]|B[z][k]);
  if(z<8){
   parent[i]=old;auto ca=cap+264*old++;
   for(int v=0;v<n;v++){
    int j=v<8?v:(v==8&&b==9?8+(a[8]&255):8+(t[v-b]&255));
    if(!ca[j])L[i][v>>6]&=~(U(1)<<(v&63));
   }
  }
  if(x<y&&y<z&&z<4){
   int d=6-x-y-z;vac[d]=i;
   R m={};m[0]=pinmark[d];
   for(int j=0;j<(int)t.size();j++)if(mark[t[j]]&&(t[j]&15)==(1<<d))put(m,b+j);
   for(int k=0;k<w;k++)L[i][k]&=m[k];
  }
 }
 vector<vector<int>> next(s);
 for(int i=0;i<s;i++){
  auto [x,y,z]=cs[i];bool seen[165]={};
  for(int e=(1<<x)|a[x];e;e&=e-1)for(int f=(1<<y)|a[y];f;f&=f-1)
   for(int g=(1<<z)|a[z];g;g&=g-1){
    int u=__builtin_ctz(e),v=__builtin_ctz(f),k=__builtin_ctz(g);
    if(u>v)swap(u,v);if(v>k)swap(v,k);if(u>v)swap(u,v);
    int h=ix[u][v][k];if(!seen[h]){seen[h]=true;next[i].push_back(h);}
   }
 }
 while(true){
  for(int d=0;d<4;d++)if(!get(L[vac[d]],4+d))return 0;
  bool diff=false;
  for(int i=0;i<s;i++){
   P[i]={};
   for(int k=0;k<w;k++)for(U m=L[i][k];m;m&=m-1){
    auto& row=B[64*k+__builtin_ctzll(m)];
    for(int j=0;j<w;j++)P[i][j]|=row[j];
   }
  }
  for(int i=0;i<s;i++){
   V[i]=L[i];
   for(auto h:next[i])for(int j=0;j<w;j++)V[i][j]&=P[h][j];
   diff|=(V[i]!=L[i]);
  }
  if(!diff)break;
  L.swap(V);
 }
 for(int i=0;i<s;i++)if(parent[i]>=0){
  if(b==9){out[parent[i]]=get(L[i],8);continue;}
  auto o=out+264*parent[i];
  for(int j=0;j<8;j++)o[j]=get(L[i],j);
  for(int j=0;j<(int)t.size();j++)o[8+t[j]]=get(L[i],b+j);
 }
 return 1;
}
'''
(work/"s.cpp").write_text(src)
subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                str(work/"s.cpp"),"-o",str(work/"s.so")],check=True)
lib=ct.CDLL(str(work/"s.so"));lib.init()
ptr=lambda a:a.ctypes.data_as(ct.c_void_p)
lib.solve.argtypes=[ct.c_int]+[ct.c_void_p]*6
def game(a,ok,m,p,caps):
    b=len(a)
    out=np.zeros((120,264) if b==8 else (120,),np.uint8)
    a=np.asarray(a,np.uint16);p=np.asarray(p,np.uint16)
    ok=np.ascontiguousarray(ok,np.uint8);m=np.ascontiguousarray(m,np.uint8)
    assert a.max()<1<<b and len(ok)==len(m)==1<<b
    return lib.solve(b,ptr(a),ptr(ok),ptr(m),ptr(p),ptr(caps),ptr(out)),out

E=list(it.combinations(range(4),2)); X=np.arange(256); Z=np.arange(512)
cores={'paw':[(0,1),(1,2),(2,0),(0,3)],'claw':[(0,1),(0,2),(0,3)],
       'C4':[(0,1),(1,2),(2,3),(3,0)],'diamond':E[:-1],'K4':E}
reps={'paw':[51,52,53,55,59,61,63],'claw':[0,1,3,7,25,27,30,31,59,63],
      'C4':[0,2,7,19,23,30,31,45,47,63],
      'diamond':[0,1,7,30,31,32,35,39,42,43,45,46,47,62,63],
      'K4':[0,1,7,13,15,30,31,63]}
def graph(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j;a[j]|=1<<i
    return a
def enc(a,p):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(it.combinations(p,2)))
cs=list(it.combinations_with_replacement(range(8),3))
vi=[cs.index(tuple(j for j in range(4) if j!=d)) for d in range(4)]
pin=[1<<(4+d) for d in range(4)]
color=np.array([{1:0,2:1,4:2,8:3}.get(int(x)&15,-1) for x in X])
swapH=np.zeros((64,256),int)
for h,t in it.product(range(64),range(256)):
    g=h;c=color[t]
    if c>=0:
        for i,(v,w) in enumerate(E):
            if c in (v,w):g=(g&~(1<<i))|(((t>>(4+v+w-c))&1)<<i)
    swapH[h,t]=g
allmaps=[]
for p in it.permutations(range(4)):
    hh=[enc(graph(4,[e for j,e in enumerate(E) if h>>j&1]),p) for h in range(64)]
    tt=sum((((X>>p[j])&1)<<j)|(((X>>(4+p[j]))&1)<<(4+j)) for j in range(4))
    allmaps.append((hh,tt))
def run(name,deadline):
    core=cores[name];hcore=enc(graph(4,core),range(4))
    maps=[(hh,tt) for hh,tt in allmaps if hh[hcore]==hcore]
    H=np.zeros(64,bool);A=np.zeros((64,256),bool);S=A.copy()
    caps={};base={}
    for h in reps[name]:
        for hh,tt in maps:H[hh[h]]=1
        base[h]=graph(8,core+[(i,4+i) for i in range(4)]
                      +[(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
        caps[h]=np.ones((120,264),np.uint8)
    A[H]=(X&15)!=0;S[H]=color>=0
    for itn in range(12):
        if not H.any():break
        nH=H.copy();nA=A.copy();nS=S.copy();diff=False;calls=0
        for h,a in base.items():
            if not H[h]:continue
            if time.monotonic()>deadline:
                print(name,'stopped before completing round',itn+1,'at',h,flush=True)
                return
            s=S[h]&H[swapH[h]]
            for d in range(4):
                sel=np.flatnonzero(s&(color==d))
                back=a[4+d]|(X[sel]&(1<<(4+d)))
                s[sel]&=S[swapH[h,sel],back]
            ok,cap=game(a,A[h],s,pin,caps[h]);calls+=1
            allow=A[h].copy();mark=s.copy()
            if ok:
                # The (v,v,v) placement need not admit every vertex, so
                # only a full child test can erase an unmarked type.
                for t in np.flatnonzero(allow):
                    t=int(t);c=color[t]
                    ap=[m|(((t>>i)&1)<<8) for i,m in enumerate(a)]+[t]
                    use=allow[Z&255]
                    mk=mark[Z&255].copy()
                    for d in range(4):
                        ii=np.flatnonzero(mk&(color[Z&255]==d))
                        re=(t&~(1<<(4+d)))|(((ii>>8)&1)<<(4+d))
                        mk[ii]&=A[swapH[h,ii&255],re]
                    pm=pin.copy()
                    if mark[t]:pm[c]|=256
                    yes,v=game(ap,use,mk,pm,cap);calls+=1
                    if not yes:
                        allow[t]=mark[t]=False;cap[:,8+t]=0;continue
                    cap[:,8+t]&=v
                    if mark[t] and not v[vi[c]]:mark[t]=False
                    if mark[t]:
                        g=swapH[h,t]
                        zz=((Z&255)&~(1<<(4+c)))|(((Z>>8)&1)<<(4+c))
                        mx=mk&S[g,zz]
                        for d in range(4):
                            ii=np.flatnonzero(mx&(color[Z&255]==d))
                            re=(t&~(1<<(4+d)))|(((ii>>8)&1)<<(4+d))
                            mx[ii]&=S[swapH[h,ii&255],re]
                        yes,v=game(ap,use&A[g,zz],mx,pm,cap);calls+=1
                        if not yes or not v[vi[c]]:
                            mark[t]=False;cap[vi[c],8+t]=0
                diff|=not np.array_equal(caps[h],cap)
                caps[h]=cap
            else:
                allow[:]=mark[:]=False
            for hh,tt in maps:
                nH[hh[h]] &= bool(ok)
                nA[hh[h],tt]&=allow
                nS[hh[h],tt]&=mark
        diff|=not(np.array_equal(nA,A) and np.array_equal(nS,S) and np.array_equal(nH,H))
        H,A,S=nH,nA,nS
        print(name,'round',itn+1,'H/extra/marked',int(H.sum()),int(A.sum()),int(S.sum()),
              'pin games',calls,'representatives',[h for h in base if H[h]],flush=True)
        if not diff:break

start=time.monotonic()
print('engine',work,flush=True)
for j,name in enumerate(cores):
    now=time.monotonic()
    run(name,now+max(0,(start+275-now)/(len(cores)-j)))
```
