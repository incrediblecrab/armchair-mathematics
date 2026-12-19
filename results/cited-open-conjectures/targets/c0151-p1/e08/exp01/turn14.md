```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, shutil, subprocess, tempfile, time
from pathlib import Path
import numpy as np
import networkx as nx

codes=['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
X=(np.arange(1024)[:,None]>>np.arange(10))&1
def words(t,d):
    return np.array(list(it.combinations_with_replacement(range(t),d)),dtype=int)
W2,W5=words(10,2),words(10,5)
tuples=np.indices((10,)*5).reshape(5,-1)
p5=np.array([10000,1000,100,10,1])
idx=np.searchsorted(W5@p5, np.sort(tuples,axis=0).T@p5)
def banks(G):
    A=nx.to_numpy_array(G,dtype=int)
    ind=set(map(int,np.flatnonzero(((X@A)*X).sum(1)==0)))
    col={s|a for s in {b|c for b in ind for c in ind} for a in ind}
    ds=[]
    for s in sorted(col):
        if any(s|(1<<i) in col for i in range(10) if not s>>i&1):continue
        h=X[s];D=4-6*A-3*A*(1-np.outer(h,h))
        ds.append(D)
        for a in ind:
            if a&~s:continue
            for b in ind:
                if b&~s or a&b or b<a:continue
                c=s^a^b
                if c<b or c not in ind:continue
                H=X[[a,b,c]]
                ds.append(D-6*H.T@H+2*np.outer(h,h))
    for delta in ind:
        if (1023^delta) not in col:continue
        h=X[1023^delta];C=A*(1-np.outer(h,h))
        D=4-6*A-3*C
        for k in (3,5,7,9,11,13,15,16):
            ds.append(4*64**2*D+81*(64*k*C-k*k))
    ds=np.unique(ds,axis=0)
    i,j=W2.T
    P2=ds[:,i,j]*(1+(i!=j))
    ys={(1,)*10}
    for s in it.combinations(range(10),6):
        H=G.subgraph(s)
        if sorted(dict(H.degree()).values())==[3,3,3,3,3,5]:
            hub=next(i for i,d in H.degree if d==5)
            b=np.zeros(10,int);b[list(s)]=1;b[hub]=3
            ys.add(tuple(A@b))
    i,j,k,l,m=tuples
    e=A[i,j];f=e*A[j,k];g=f*A[k,l]
    tri=f*A[k,i];four=g*A[l,i];path4=g*A[l,m]
    P5=[]
    for yy in sorted(ys):
        y=np.array(yy)
        def collect(v):
            out=np.zeros(len(W5),dtype=np.int64)
            np.add.at(out,idx,v)
            return out
        base=collect(y[m]**2*(4-9*e))
        t3=collect(y[m]**2*tri-y[i]*y[l]*g)
        t4=collect(y[m]**2*four-y[i]*y[m]*path4)
        for u4 in (11,12,13,15,17):
            P5.append(16*base-9*(8*u4*t3+u4*u4*t4))
    P5=np.array(P5)
    for P,d in ((P2,2),(P5,5)):
        P//=np.gcd.reduce(abs(P),axis=1)[:,None]
        assert abs(P).max()<2**31
        assert int(abs(P).sum(1).max())*math.factorial(d)*1024*4**d<2**61
    au=[[m[i] for i in range(10)] for m in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    return P2,P5,au

def decl(name,a):
    a=np.asarray(a)
    def fmt(x):
        return str(int(x)) if not x.ndim else "{"+",".join(fmt(t) for t in x)+"}"
    return "static constexpr int "+name+"".join("[%d]"%n for n in a.shape)+"="+fmt(a)+";\n"

header=""
for d,wd in ((2,W2),(5,W5)):
    ws=[tuple(w) for w in words(4,d)]
    ix={w:i for i,w in enumerate(ws)}
    look=np.full(4096,-1)
    for i,w in enumerate(ws):look[sum(1<<(3*j) for j in w)]=i
    header+=decl("W"+str(d),wd)+decl("L"+str(d),look)
    header+=decl("F"+str(d),[math.prod(math.factorial(w.count(j)) for j in range(4)) for w in ws])
    steps=[]
    before=[(i*i-97*i+11)*(1<<d) for i in range(len(ws))]
    for i,j in it.product(range(4),repeat=2):
        seq=[]
        if i!=j:
            for level in range(1,d+1):
                for a,w in sorted(enumerate(ws),key=lambda aw:-aw[1].count(i)):
                    if w.count(i)<level:continue
                    q=list(w);q.remove(i);q.append(j)
                    seq.append((a,ix[tuple(sorted(q))]))
            for shift in (0,1):
                got=before.copy()
                for a,b in seq:got[a]=(got[a]+got[b])>>shift
                for a,w in enumerate(ws):
                    h=w.count(i);q=list(w);v=0
                    for l in range(h+1):
                        v+=math.comb(h,l)*before[ix[tuple(sorted(q))]]
                        if l<h:q.remove(i);q.append(j)
                    assert got[a]==v>>(shift*h)
        steps.append(seq)
    width=max(map(len,steps))+1
    header+=decl("S"+str(d),[s+[(-1,-1)]*(width-len(s)) for s in steps])

source=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <set>
#include <vector>
#include "data.h"
using LL=int64_t; using V=std::array<std::array<double,4>,4>;
struct Net { int d; std::array<LL,56>b{}; };
std::vector<int>P2,P5;std::vector<std::array<int,10>>autos;
int tag[10],n2,n5,local,sec;bool timeout=false;
LL total=0,passed=0,fallback=0,failed=0,nodes=0,leaf[6]={};
auto start=std::chrono::steady_clock::now();
template<int D,int K,int C>
void root(std::vector<Net>& b,const int(&W)[K][D],const std::vector<int>& P,int nr,
          const int(&F)[C], const int* L){
 int ix[K];for(int k=0;k<K;k++){
   int key=0;for(int j:W[k])key+=1<<(3*tag[j]);ix[k]=L[key];}
 for(int a=0;a<nr;a++){Net p;p.d=D;const auto*r=P.data()+a*K;
   for(int k=0;k<K;k++)p.b[ix[k]]+=r[k];
   for(int k=0;k<C;k++)p.b[k]*=LL(F[k])*1024;
   b.push_back(p);}
}
template<class S> void trans(Net&p,const S&s,int shift){
 for(auto&e:s){if(e[0]<0)break;p.b[e[0]]=(p.b[e[0]]+p.b[e[1]])>>shift;}
}
void update(std::vector<Net>&b,int i,int j,int shift){
 for(auto&p:b){if(p.d==2)trans(p,S2[4*i+j],shift);else trans(p,S5[4*i+j],shift);}
}
bool cover(std::vector<Net>b,V v,int depth,int budget){
 ++nodes;++local;int write=0;
 for(unsigned k=0;k<b.size();k++){
  auto mm=std::minmax_element(b[k].b.begin(),b[k].b.begin()+(b[k].d==2?10:56));
  if(*mm.first>=0){leaf[b[k].d]++;return true;}
  if(*mm.second>0){if(int(k)!=write)b[write]=b[k];write++;}
 }
 if(!write||depth>=48||local>budget)return false;
 b.resize(write);
 double best=-1;int i=0,j=1;
 for(int a=0;a<4;a++)for(int c=0;c<a;c++){
  double q=0;for(int z=0;z<4;z++){double x=v[a][z]-v[c][z];q+=x*x;}
  if(q>best){best=q;i=a;j=c;}
 }
 for(int k=0;k<2;k++){
  auto h=b;auto u=v;for(int z=0;z<4;z++)u[i][z]=(v[i][z]+v[j][z])*.5;
  update(h,i,j,1);if(!cover(std::move(h),u,depth+1,budget))return false;
  std::swap(i,j);
 }
 return true;
}
void rec(int i,int groups){
 if(timeout||10-i+groups<4)return;
 if(i<10){for(int j=0;j<std::min(4,groups+1);j++){
   tag[i]=j;rec(i+1,std::max(groups,j+1));}return;}
 int original=0;for(int k:tag)original=4*original+k;
 std::set<int> orbit;
 for(auto&au:autos){int mp[4]={-1,-1,-1,-1},next=0,code=0;
   for(int k:au){int c=tag[k];if(mp[c]<0)mp[c]=next++;code=4*code+mp[c];}
   if(code<original)return;orbit.insert(code);}
 std::vector<Net>b;b.reserve(n2+n5);
 root(b,W2,P2,n2,F2,L2);root(b,W5,P5,n5,F5,L5);
 V v{};for(int k=0;k<4;k++)v[k][k]=1;
 local=0;total+=orbit.size();
 bool ok=cover(b,v,0,5000);
 if(!ok){
  fallback+=orbit.size(); std::array<int,4> order={0,1,2,3};ok=true;
  do{auto h=b;auto u=v;
    for(int k=1;k<4;k++){int a=order[k],c=order[k-1];
      update(h,a,c,0);for(int z=0;z<4;z++)u[a][z]+=u[c][z];}
    local=0;if(!cover(std::move(h),u,0,60000)){ok=false;break;}
  }while(std::next_permutation(order.begin(),order.end()));
 }
 if(ok)passed+=orbit.size();else{failed+=orbit.size();printf(" unresolved ");for(int a:tag)printf("%d",a);printf(" orbit %zu\n",orbit.size());}
 if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>sec)timeout=true;
}
int main(int argc,char**argv){
 sec=atoi(argv[1]);int h[3];if(fread(h,4,3,stdin)!=3)return 2;
 n2=h[0];n5=h[1];autos.resize(h[2]);P2.resize(n2*55);P5.resize(n5*2002);
 if(fread(P2.data(),4,P2.size(),stdin)!=P2.size()||fread(P5.data(),4,P5.size(),stdin)!=P5.size()||
    fread(autos.data(),4,autos.size()*10,stdin)!=autos.size()*10)return 2;
 rec(0,0);printf("passed %lld; unresolved %lld; unvisited %lld; ordered fallback %lld; nodes %lld; leaves D/J %lld U %lld\n",
 (long long)passed,(long long)failed,34105LL-total,(long long)fallback,(long long)nodes,(long long)leaf[2],(long long)leaf[5]);}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    p=Path(td);(p/"data.h").write_text(header);(p/"run.cpp").write_text(source)
    subprocess.run([shutil.which("c++"),"-std=c++20","-O3","-o",str(p/"run"),str(p/"run.cpp")],check=True)
    for g in (14,5,19,4,3,15,16,6,1,17):
        left=255-time.monotonic()+start
        if left<5:break
        P2,P5,au=banks(nx.from_graph6_bytes(codes[g].encode()))
        data=b"".join(np.asarray(a,dtype=np.int32).tobytes() for a in
                      ([len(P2),len(P5),len(au)],P2,P5,au))
        run=subprocess.run([str(p/"run"),str(max(2,int(left)))],input=data,stdout=subprocess.PIPE,check=True)
        print(g,codes[g],run.stdout.decode().strip(),"elapsed",round(time.monotonic()-start,1),flush=True)
```
