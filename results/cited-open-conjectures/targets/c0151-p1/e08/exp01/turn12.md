```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np

# Audit and redo the four-level cover. Turn 11 updated each de Casteljau
# layer in place in lexicographic order. For one edge orientation that can
# read an already-updated source. Use decreasing multiplicity of the vertex
# being replaced, and verify EVERY kernel against direct polarization.
codes = ['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
atom = [1 << (3*i) for i in range(10)]
words = {d:list(it.combinations_with_replacement(range(10),d)) for d in (2,5)}
keys = {d:[sum(atom[i] for i in w) for w in ws] for d,ws in words.items()}
X = (np.arange(1024)[:,None]>>np.arange(10))&1

def mul(p,q):
    r=Counter()
    for a,c in p.items():
        for b,d in q.items(): r[a+b]+=c*d
    return r
def add(p,q,c):
    for a,b in q.items(): p[a]+=c*b
    return p
N=dict.fromkeys(atom,1)
NP=[{0:1}]
for _ in range(4): NP.append(mul(NP[-1],N))

def banks(G):
    A=nx.to_numpy_array(G,dtype=int)
    ind={int(s) for s in np.flatnonzero(((X@A)*X).sum(1)==0)}
    col={s|a for s in {b|c for b in ind for c in ind} for a in ind}
    keep=[s for s in col if not any((s|1<<i) in col for i in range(10) if not s>>i&1)]
    ds=[]
    for s in keep:
        h=X[s]
        D=4*np.ones_like(A)-6*A-3*A*(1-np.outer(h,h))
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
        D=4*np.ones_like(A)-6*A-3*C
        for k in (3,5,7,9,11,13,15,16):
            ds.append(4*64**2*D+81*(64*k*C-k*k*np.ones_like(A)))
    ds=np.unique(ds,axis=0)
    P2=np.stack([ds[:,i,j]*(1+int(i!=j)) for i,j in words[2]],axis=1)
    T=[Counter() for _ in range(5)]
    paths=[[] for _ in range(5)]
    for root in range(10):
        def go(i,a,k):
            if k>=2:
                paths[k].append((a,root,i))
                if i==root: T[k][a-atom[root]]+=1
            if k<4:
                for j in G[i]: go(j,a+atom[j],k+1)
        go(root,atom[root],0)
    ys={(1,)*10}
    for s in it.combinations(range(10),6):
        H=G.subgraph(s)
        if sorted(dict(H.degree()).values())==[3,3,3,3,3,5]:
            hub=next(i for i,d in H.degree if d==5)
            b=np.zeros(10,int); b[list(s)]=1; b[hub]=3
            ys.add(tuple(map(int,A@b)))
    us=[]
    for y in sorted(ys):
        h={atom[i]:y[i]**2 for i in range(10)}
        base=add(Counter(),mul(h,NP[4]),4)
        add(base,mul(mul(h,T[2]),NP[2]),-9)
        f={}
        for k in (3,4):
            q=mul(h,T[k])
            for a,i,j in paths[k]: q[a]-=y[i]*y[j]
            f[k]=mul(q,NP[4-k])
        for u4 in (11,12,13,15,17):
            p=add(Counter(),base,16)
            add(p,f[3],-9*8*u4)
            add(p,f[4],-9*u4*u4)
            us.append([p.get(a,0) for a in keys[5]])
    P5=np.array(us,dtype=np.int64)
    for d,P in ((2,P2),(5,P5)):
        P//=np.gcd.reduce(abs(P),axis=1)[:,None]
        assert int(abs(P).max())<2**31
    autos=[[m[i] for i in range(10)] for m in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    return P2,P5,autos

def cpp_array(name,a):
    a=np.asarray(a)
    def fmt(x):
        return str(int(x)) if not x.ndim else "{"+",".join(fmt(t) for t in x)+"}"
    return "static constexpr int "+name+"".join("["+str(n)+"]" for n in a.shape)+"="+fmt(a)+";\n"

header=""
for d in (2,5):
    ws=list(it.combinations_with_replacement(range(4),d))
    ix={w:i for i,w in enumerate(ws)}
    look=np.full(4096,-1)
    for i,w in enumerate(ws): look[sum(1<<(3*j) for j in w)]=i
    header+=cpp_array("W"+str(d),words[d])+cpp_array("L"+str(d),look)
    header+=cpp_array("F"+str(d),[math.prod(math.factorial(w.count(j)) for j in range(4)) for w in ws])
    steps=[]
    before=[(i*i-97*i+11)*(1<<d) for i in range(len(ws))]
    for i,j in it.product(range(4),repeat=2):
        seq=[]
        if i!=j:
            for k in range(1,d+1):
                for h in range(d,k-1,-1):
                    for a,w in enumerate(ws):
                        if w.count(i)!=h: continue
                        q=list(w);q.remove(i);q.append(j)
                        seq.append((a,ix[tuple(sorted(q))]))
            got=before.copy()
            for a,b in seq: got[a]=(got[a]+got[b])//2
            for a,w in enumerate(ws):
                m=w.count(i)
                q=list(w); val=0
                for l in range(m+1):
                    val+=math.comb(m,l)*before[ix[tuple(sorted(q))]]
                    if l<m: q.remove(i);q.append(j)
                assert got[a]==val//(1<<m)
        steps.append(seq)
    width=max(map(len,steps))+1
    header+=cpp_array("S"+str(d),[s+[(-1,-1)]*(width-len(s)) for s in steps])
print("All 24 oriented degree-2/5 midpoint kernels match direct polarization.",flush=True)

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
using LL=int64_t;
struct Net { int d; std::array<LL,56> b{}; };
using V=std::array<std::array<double,4>,4>;
std::vector<int> P2,P5;
std::vector<std::array<int,10>> autos;
int tag[10],nr2,nr5,local,limit_sec,examples;
LL scale2,scale5,represented=0,passed=0,failed=0,nodes=0,leaves[6]={};
bool timeout=false;
auto start=std::chrono::steady_clock::now();
template<int D,int K,int C>
void root(std::vector<Net>& b,const int(&W)[K][D],const std::vector<int>& P,int nr,
          const int(&F)[C], const int* L,LL scale){
  int ix[K];
  for(int k=0;k<K;k++){
    int key=0; for(int j:W[k])key+=1<<(3*tag[j]);
    ix[k]=L[key];
  }
  for(int a=0;a<nr;a++){
    Net p; p.d=D;const auto* row=P.data()+a*K;
    for(int k=0;k<K;k++)p.b[ix[k]]+=row[k];
    for(int k=0;k<C;k++)p.b[k]*=LL(F[k])*scale;
    b.push_back(p);
  }
}
template<class Steps> inline void half(Net& p,const Steps& st){
  for(const auto& e:st){
    if(e[0]<0)break;
    p.b[e[0]]=(p.b[e[0]]+p.b[e[1]])>>1;
  }
}
bool cover(std::vector<Net> b,V v,int depth){
  ++nodes;++local;
  int write=0;
  for(unsigned k=0;k<b.size();k++){
    int n=b[k].d==2?10:56;
    auto mm=std::minmax_element(b[k].b.begin(),b[k].b.begin()+n);
    if(*mm.first>=0){leaves[b[k].d]++;return true;}
    if(*mm.second>0){
      if(int(k)!=write)b[write]=b[k];
      write++;
    }
  }
  if(!write||depth>=65||local>50000)return false;
  b.resize(write);
  double best=-1;int i=0,j=1;
  for(int a=0;a<4;a++)for(int c=0;c<a;c++){
    double q=0;for(int z=0;z<4;z++){double x=v[a][z]-v[c][z];q+=x*x;}
    if(q>best){best=q;i=a;j=c;}
  }
  for(int k=0;k<2;k++){
    V u=v;
    for(int z=0;z<4;z++)u[i][z]=(v[i][z]+v[j][z])*.5;
    auto h=b;
    for(auto& p:h){
      if(p.d==2)half(p,S2[4*i+j]);else half(p,S5[4*i+j]);
    }
    if(!cover(std::move(h),u,depth+1))return false;
    std::swap(i,j);
  }
  return true;
}
void rec(int i,int groups){
 if(timeout||10-i+groups<4)return;
 if(i<10){for(int j=0;j<std::min(4,groups+1);j++){
   tag[i]=j;rec(i+1,std::max(groups,j+1));
 }return;}
 int original=0;
 for(int k:tag)original=4*original+k;
 std::set<int> orbit;
 for(auto& au:autos){
   int mp[4]={-1,-1,-1,-1},next=0,code=0;
   for(int k:au){int c=tag[k];if(mp[c]<0)mp[c]=next++;code=4*code+mp[c];}
   if(code<original)return;
   orbit.insert(code);
 }
 std::vector<Net> b;b.reserve(nr2+nr5);
 root(b,W2,P2,nr2,F2,L2,scale2);root(b,W5,P5,nr5,F5,L5,scale5);
 V v{};for(int k=0;k<4;k++)v[k][k]=1;
 local=0;represented+=orbit.size();
 if(cover(std::move(b),v,0))passed+=orbit.size();
 else{
   failed+=orbit.size();
   if(examples++<5){printf(" residual ");for(int c:tag)printf("%d",c);printf(" orbit %zu\n",orbit.size());}
 }
 if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>limit_sec)
   timeout=true;
}
int main(int argc,char**argv){
 limit_sec=atoi(argv[1]);
 int z[5]; if(fread(z,sizeof(int),5,stdin)!=5)return 2;
 nr2=z[0];nr5=z[1];autos.resize(z[2]);scale2=z[3];scale5=z[4];
 P2.resize(nr2*55);P5.resize(nr5*2002);
 if(fread(P2.data(),sizeof(int),P2.size(),stdin)!=P2.size()||
    fread(P5.data(),sizeof(int),P5.size(),stdin)!=P5.size()||
    fread(autos.data(),sizeof(int),autos.size()*10,stdin)!=autos.size()*10)return 2;
 rec(0,0);
 printf("represented %lld passed %lld unresolved %lld not visited %lld nodes %lld leaves D/J %lld U %lld\n",
 (long long)represented,(long long)passed,(long long)failed,34105LL-represented,(long long)nodes,
 (long long)leaves[2],(long long)leaves[5]);
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"data.h").write_text(header)
    (p/"run.cpp").write_text(source)
    subprocess.run([shutil.which("c++"),"-std=c++20","-O3","-o",str(p/"run"),str(p/"run.cpp")],check=True)
    for g in (6,11,2,10,3,12,20,7,1,16,8,4,0,9,13,15,17,18,19,5,14):
        left=245-(time.monotonic()-start)
        if left<5:break
        G=nx.from_graph6_bytes(codes[g].encode())
        P2,P5,au=banks(G)
        scales=[min(2**26,(2**59)//(math.factorial(d)*int(abs(P).sum(1).max())))
                for d,P in ((2,P2),(5,P5))]
        assert min(scales)>0
        data=b"".join(np.asarray(a,dtype=np.int32).tobytes() for a in
                      ([len(P2),len(P5),len(au),*scales],P2,P5,au))
        run=subprocess.run([str(p/"run"),str(max(2,int(245-time.monotonic()+start)))],
                           input=data,stdout=subprocess.PIPE,check=True)
        print("core",g,codes[g],"elapsed",round(time.monotonic()-start,1),
              run.stdout.decode().strip(),flush=True)
```
