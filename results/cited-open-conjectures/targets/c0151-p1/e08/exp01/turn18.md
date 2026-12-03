```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import numpy as np
import networkx as nx

# Try to close a whole ten-independent-weight core, not just another tagged
# subspace. Work modulo automorphisms, with exact sign tests on each subcone.
code = "IHUuS~k{_"
G = nx.from_graph6_bytes(code.encode())
A = nx.to_numpy_array(G, dtype=np.int64)
X = (np.arange(1024)[:,None] >> np.arange(10)) & 1
ind = set(map(int,np.flatnonzero(((X@A)*X).sum(1)==0)))
col = {s|a for s in {b|c for b in ind for c in ind} for a in ind}
ds = []
for s in sorted(col):
    if any((s|1<<i) in col for i in range(10) if not s>>i&1):
        continue
    h = X[s]
    D = 4-6*A-3*A*(1-np.outer(h,h))
    ds.append(D)
    for a in ind:
        if a&~s: continue
        for b in ind:
            if b&~s or a&b or b<a: continue
            c=s^a^b
            if c<b or c not in ind: continue
            H=X[[a,b,c]]
            ds.append(D-6*H.T@H+2*np.outer(h,h))
for delta in ind:
    if (1023^delta) not in col: continue
    h=X[1023^delta]; C=A*(1-np.outer(h,h))
    D=4-6*A-3*C
    for k in (3,5,7,9,11,13,15,16):
        ds.append(4*64**2*D+81*(64*k*C-k*k))
ds=np.unique(ds,axis=0)
ds//=np.gcd.reduce(abs(ds).reshape(len(ds),-1),axis=1)[:,None,None]

W5=np.array(list(it.combinations_with_replacement(range(10),5)))
digits=np.indices((10,)*5).reshape(5,-1)
pow10=np.array([10000,1000,100,10,1])
idx=np.searchsorted(W5@pow10,np.sort(digits,axis=0).T@pow10)
i,j,k,l,m=digits
e=A[i,j]; f=e*A[j,k]; g=f*A[k,l]
tri=f*A[k,i]; four=g*A[l,i]; path4=g*A[l,m]
ys={(1,)*10}
for s in it.combinations(range(10),6):
    H=G.subgraph(s)
    if sorted(dict(H.degree()).values())==[3,3,3,3,3,5]:
        hub=next(i for i,d in H.degree if d==5)
        b=np.zeros(10,int); b[list(s)]=1;b[hub]=3
        ys.add(tuple(np.maximum(1,A@b)))
def collect(v):
    out=np.zeros(len(W5),dtype=np.int64)
    np.add.at(out,idx,v)
    return out
P=[]
for yy in sorted(ys):
    y=np.array(yy)
    base=collect(y[m]**2*(4-9*e))
    t3=collect(y[m]**2*tri-y[i]*y[l]*g)
    t4=collect(y[m]**2*four-y[i]*y[m]*path4)
    u4=14
    P.append(16*base-9*(8*u4*t3+u4*u4*t4))
P=np.array(P)*np.array([math.prod(math.factorial(list(w).count(i)) for i in set(w)) for w in W5])
P//=np.gcd.reduce(abs(P),axis=1)[:,None]
P=P[:,idx]
assert int(abs(P).sum(1).max())*30000 < 2**62

# Compute the exact initial deletion failures. A full order has trivial
# stabilizer; one representative therefore accounts for |Aut(G)| orders.
autos=[np.array([a[i] for i in range(10)]) for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
I,K=np.where((np.arange(1024)[:,None]&np.arange(1024))==np.arange(1024)[:,None])
S=np.empty((1024,1024),np.uint16)
S[I,K]=np.arange(len(I),dtype=np.uint16)
flags=np.stack([((X@B)[I]*X[K]).sum(1)>=0 for B in ds],axis=1)
flags=np.pad(flags,((0,0),(0,(-len(ds))%64)))
lut=np.packbits(flags,axis=1,bitorder="little").copy().view("<u8")
pairs=[(a,b) for a in range(10) for b in range(a,10)]
groups=[]
for h in range(10):
    if h!=min(a[h] for a in autos):continue
    fix=[a for a in autos if a[h]==h and not np.array_equal(a,np.arange(10))]
    perms=np.array([(h,)+q for q in it.permutations([i for i in range(10) if i!=h])],np.uint8)
    for a in fix:
        aq=a[perms]
        ix=(perms!=aq).argmax(1)
        keep=perms[np.arange(len(ix)),ix]<aq[np.arange(len(ix)),ix]
        perms=perms[keep]
    left=[]
    for q in np.array_split(perms,30):
        r=np.bitwise_or.accumulate(1<<q.astype(np.uint16),axis=1)
        z=lut[S[r[:,0],r[:,0]]].copy()
        for a,b in pairs[1:]:
            z &= lut[S[r[:,a],r[:,b]]]
        left.append(q[~z.any(1)])
    remaining=np.concatenate(left)
    groups.append((h,remaining))
    print("heaviest",h,"initial representatives",len(perms),"requiring subdivision or U",len(remaining),flush=True)

# Degree-five Bernstein coefficients on normalized root rays are precomputed
# by one integer zeta transform per Perron witness, then rounded DOWN to int16.
# Subdivision preserves this lower bound. On a quadratic deletion gap B,
# also allow B = nonnegative matrix + symmetric diagonally dominant Z-matrix
# after positive diagonal scaling; this handles tangencies without a mesh.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using L=int64_t;using H=int16_t;
using Pt=std::array<double,10>;using Geo=std::array<Pt,10>;
struct Dnet{std::array<L,55>b;int id;};
using Unet=std::array<H,2002>;
struct State{std::vector<Dnet>d;std::vector<Unet>u;};
int ij[10][10];double invscale[500];
std::array<std::vector<std::pair<int,int>>,100> steps;
std::vector<std::array<int,5>> words;
std::vector<std::vector<H>> lut;
int pw[10],nroot,nD,nU,budget,local;
long long nodes=0,ld=0,lu=0,ls=0;
void tables(){
 int v=0;for(int a=0;a<10;a++)for(int b=a;b<10;b++)ij[a][b]=ij[b][a]=v++;
 int lookup[100000];std::fill(lookup,lookup+100000,-1);
 for(int m=0;m<100000;m++){int x=m;std::array<int,5> w;
  for(int j=4;j>=0;j--){w[j]=x%10;x/=10;}
  if(std::is_sorted(w.begin(),w.end())){lookup[m]=int(words.size());words.push_back(w);}}
 for(int i=0;i<10;i++)for(int j=0;j<10;j++)if(i!=j){
  auto& s=steps[10*i+j];
  for(int k=1;k<=5;k++)for(int h=5;h>=k;h--)for(int a=0;a<2002;a++){
   auto w=words[a];if(std::count(w.begin(),w.end(),i)!=h)continue;
   *std::find(w.begin(),w.end(),i)=j;std::sort(w.begin(),w.end());
   int x=0;for(int e:w)x=10*x+e;s.emplace_back(a,lookup[x]);
  }
 }
}
void zeta(int h,const std::vector<int>&P){
 int n=1;for(int j=0;j<10;j++){pw[j]=(j==h?0:n);if(j!=h)n*=6;}
 std::vector<int> ix(100000);for(int a=0;a<100000;a++){
  int x=a,need[10]={};for(int z=1;z<=5;z++){int i=x%10;x/=10;need[i]=std::max(need[i],z);}
  for(int j=0;j<10;j++)ix[a]+=pw[j]*need[j];}
 std::vector<int> prod(n);for(int q=0;q<n;q++){
  int t=q,nn[6]={};for(int i=0;i<9;i++){nn[t%6]++;t/=6;}
  int k=1,p=1;for(int j=5;j>=1;j--){k+=nn[j];p*=k;}prod[q]=p;}
 std::vector<L> acc(n);lut.clear();
 for(int b=0;b<nU;b++){
  int size=1;std::fill(acc.begin(),acc.end(),0);
  for(int i=0;i<100000;i++){int v=P[b*100000+i];acc[ix[i]]+=v;size=std::max(size,abs(v));}
  for(int p=1;p<n;p*=6)for(int s=0;s<n;s+=6*p)
   for(int j=s+p;j<s+6*p;j++)acc[j]+=acc[j-p];
  lut.emplace_back(n);auto& l=lut.back();
  for(int a=0;a<n;a++){L v=30000*acc[a],den=L(prod[a])*size;
   L q=v/den-(v%den<0);if(q< -30000||q>30000)std::abort();l[a]=H(q);}
 }
}
bool sdd(const Dnet& d){
 const auto& b=d.b;int deg[10]={};bool neg=false;
 for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(b[ij[i][j]]<0){deg[i]++;deg[j]++;neg=true;}
 if(!neg)return true;
 double x[10];for(int i=0;i<10;i++){
  if(deg[i]&&b[ij[i][i]]<=0)return false;
  x[i]=deg[i]?1.0/std::sqrt(double(b[ij[i][i]])):1.;}
 for(int k=0;k<4;k++){
  double maxx=0;for(int i=0;i<10;i++)if(deg[i])maxx=std::max(maxx,x[i]);
  L z[10];for(int i=0;i<10;i++)z[i]=deg[i]?std::max<L>(1,std::llround(x[i]/maxx*10000000)):1;
  bool ok=true;double nx[10];
  for(int i=0;i<10;i++){nx[i]=x[i];if(!deg[i])continue;
   __int128 s=0;double v=0;for(int j=0;j<10;j++)if(i!=j&&b[ij[i][j]]<0){
    L m=-b[ij[i][j]];s+=(__int128)m*z[j];v+=m*x[j];}
   if(s>(__int128)b[ij[i][i]]*z[i])ok=false;
   nx[i]=.5*(x[i]+v/b[ij[i][i]]);}
  if(ok)return true;std::copy(nx,nx+10,x);
 }return false;
}
bool cover(State s,Geo V,int level){
 nodes++;local++;
 int m=0,bi=-1,bj=-1;double best=-1e100;
 for(unsigned k=0;k<s.d.size();k++){auto& d=s.d[k];auto& b=d.b;
  L mn=b[0],mx=b[0];int ii=0,jj=0;bool diag=true;
  for(int i=0;i<10;i++){diag&=b[ij[i][i]]>=0;
   for(int j=i;j<10;j++){L v=b[ij[i][j]];if(v<mn){mn=v;ii=i;jj=j;}mx=std::max(mx,v);}}
  if(mn>=0){ld++;return true;}
  if(diag&&sdd(d)){ls++;return true;}
  if(mx<=0)continue;
  double score=mn*invscale[d.id];if(diag&&ii!=jj&&score>best){best=score;bi=ii;bj=jj;}
  if(int(k)!=m)s.d[m]=d;m++;
 }s.d.resize(m);
 m=0;for(unsigned k=0;k<s.u.size();k++){
  auto& u=s.u[k];auto mm=std::minmax_element(u.begin(),u.end());
  if(*mm.first>=0){lu++;return true;}
  if(*mm.second<=0)continue;
  if(int(k)!=m)s.u[m]=u;m++;
 }s.u.resize(m);
 if((s.d.empty()&&s.u.empty())||level>=50||local>=budget)return false;
 if(bi<0||level%5==4){
  double best=-1;for(int i=0;i<10;i++)for(int j=0;j<i;j++){
   double a=0;for(int z=0;z<10;z++){double d=V[i][z]-V[j][z];a+=d*d;}
   if(a>best){best=a;bi=i;bj=j;}
  }
 }
 for(int z=0;z<2;z++){
  State q=s;Geo W=V;
  for(int k=0;k<10;k++)W[bi][k]=(V[bi][k]+V[bj][k])*.5;
  for(auto& d:q.d){auto& b=d.b;L a=b[ij[bi][bi]],v=b[ij[bi][bj]],c=b[ij[bj][bj]];
   for(int k=0;k<10;k++)if(k!=bi)b[ij[bi][k]]=(b[ij[bi][k]]+b[ij[bj][k]])>>1;
   b[ij[bi][bi]]=(a+2*v+c)>>2;}
  for(auto& u:q.u)for(auto [a,b]:steps[10*bi+bj])u[a]=(int(u[a])+u[b])>>1;
  if(!cover(std::move(q),W,level+1))return false;
  std::swap(bi,bj);
 }return true;
}
int main(int argc,char**argv){
 int hdr[4];if(fread(hdr,4,4,stdin)!=4)return 2;
 nD=hdr[0];nU=hdr[1];int h=hdr[2];nroot=hdr[3];budget=atoi(argv[1]);int secs=atoi(argv[2]);
 std::vector<int>D(nD*100),P(nU*100000);std::vector<std::array<unsigned char,10>> roots(nroot);
 if(fread(D.data(),4,D.size(),stdin)!=D.size()||fread(P.data(),4,P.size(),stdin)!=P.size()||
    fread(roots.data(),10,roots.size(),stdin)!=roots.size())return 2;
 tables();zeta(h,P);
 auto start=std::chrono::steady_clock::now();int done=0,pass=0,fail=0;bool example=false;
 for(auto pi:roots){
  State s;Geo V{};int pre[10],x=0;
  for(int i=0;i<10;i++){x+=pw[pi[i]];pre[i]=x;for(int j=0;j<=i;j++)V[i][pi[j]]=1./(i+1);}
  for(int b=0;b<nD;b++){
   auto* d=D.data()+100*b;Dnet r;r.id=b;int cap=1;int raw[11][11]={};
   for(int i=0;i<10;i++)for(int j=0;j<10;j++){
    int q=d[pi[i]*10+pi[j]];cap=std::max(cap,abs(q));
    raw[i+1][j+1]=raw[i][j+1]+raw[i+1][j]-raw[i][j]+q;}
   invscale[b]=1./cap;
   for(int i=0;i<10;i++)for(int j=i;j<10;j++)
    r.b[ij[i][j]]=L(raw[i+1][j+1])*(2520/(i+1))*(2520/(j+1))*1024;
   s.d.push_back(r);
  }
  for(const auto& l:lut){Unet q;int z=0;
   for(auto& w:words){int x=0;for(int j:w)x+=pre[j];q[z++]=l[x];}s.u.push_back(q);}
  local=0;done++;
  if(cover(std::move(s),V,0))pass++;
  else{fail++;if(!example){printf("first residual descending order: ");for(int a:pi)printf("%d",a);puts("");example=true;}}
  if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>secs)break;
 }
 printf("heaviest %d: tested %d pass %d unresolved %d pending %d nodes %lld leaves plain %lld scaled-PSD %lld U %lld\n",
 h,done,pass,fail,nroot-done,nodes,ld,ls,lu);
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    p=Path(td);(p/"run.cpp").write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++20","-O3","-o",str(p/"run"),str(p/"run.cpp")],check=True)
    for ix,(h,q) in enumerate(groups):
        # A deterministic shuffle avoids a lexicographic-prefix bias on timeout.
        q=q[np.random.default_rng(2160+h).permutation(len(q))]
        data=b"".join(np.asarray(v,np.int32).tobytes() for v in ([len(ds),len(P),h,len(q)],ds,P))+q.tobytes()
        secs=max(5,int((238-time.monotonic()+start)/(len(groups)-ix))-3)
        out=subprocess.run([str(p/"run"),"1536",str(secs)],input=data,stdout=subprocess.PIPE,check=True)
        print(out.stdout.decode().strip(),"elapsed",round(time.monotonic()-start,1),flush=True)
```
