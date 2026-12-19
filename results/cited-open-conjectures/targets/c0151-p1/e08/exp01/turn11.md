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
from collections import Counter
import networkx as nx
import numpy as np

# Exhaust all four-level partitions on the core with the largest residual
# min U. Each partition is a whole 3-simplex, not a grid of weight choices.
code = "I@T|]ni{W"
G = nx.from_graph6_bytes(code.encode())
A = nx.to_numpy_array(G, dtype=int)
t = 10
atom = [1 << (3*i) for i in range(t)]
def prod(p,q):
    r = Counter()
    for a,c in p.items():
        for b,d in q.items(): r[a+b] += c*d
    return r
def add(p,q,c):
    for a,b in q.items(): p[a] += c*b
    return p
N = dict.fromkeys(atom,1)
NP = [{0:1}]
for _ in range(5): NP.append(prod(NP[-1],N))
def form(B):
    return {atom[i]+atom[j]:int(B[i,j])*(1+(i!=j))
            for i in range(10) for j in range(i,10)}
X = ((np.arange(1024)[:,None]>>np.arange(10))&1)
ind = {int(s) for s in np.flatnonzero(((X@A)*X).sum(1)==0)}
col = {s|a for s in {b|c for b in ind for c in ind} for a in ind}
keep = [s for s in col if not any((s|1<<i) in col for i in range(10) if not s>>i&1)]
ds = []
for s in keep:
    h = X[s]
    D = 4*np.ones_like(A)-6*A-3*A*(1-np.outer(h,h))
    ds.append(D)
    for a in ind:
        if a&~s: continue
        for b in ind:
            if b&~s or a&b or b<a: continue
            c = s^a^b
            if c<b or c not in ind: continue
            H = X[[a,b,c]]
            ds.append(D-6*H.T@H+2*np.outer(h,h))
for d in ind:
    if 1023^d not in col: continue
    h=X[1023^d]; C=A*(1-np.outer(h,h))
    D=4*np.ones_like(A)-6*A-3*C
    for k in (3,5,7,9,11,13,15,16):
        ds.append(4*64**2*D+81*(64*k*C-k*k*np.ones_like(A)))
ds = [form(B) for B in np.unique(ds,axis=0)]

T=[Counter() for _ in range(5)]
paths=[[] for _ in range(5)]
for root in range(10):
    def go(i,word,k):
        if k>=2:
            paths[k].append((word,root,i))
            if root==i: T[k][word-atom[root]]+=1
        if k<4:
            for j in G[i]: go(j,word+atom[j],k+1)
    go(root,atom[root],0)
ys={(1,)*10}
for s in it.combinations(range(10),6):
    H=G.subgraph(s)
    if nx.is_isomorphic(H,nx.wheel_graph(6)):
        hub=next(i for i,d in H.degree if d==5)
        b=np.zeros(10,int); b[list(s)]=1; b[hub]=3
        ys.add(tuple(map(int,A@b)))
us=[]
for y in sorted(ys):
    h={atom[i]:y[i]**2 for i in range(10)}
    base=add(Counter(),prod(h,NP[4]),4)
    add(base,prod(prod(h,T[2]),NP[2]),-9)
    F={}
    for k in (3,4):
        q=prod(h,T[k])
        for a,i,j in paths[k]: q[a]-=y[i]*y[j]
        F[k]=prod(q,NP[4-k])
    for u4 in (11,13,15,17):
        p=add(Counter(),base,16)
        add(p,F[3],-9*8*u4)
        add(p,F[4],-9*u4*u4)
        us.append(p)

# Exact subdivision on unnormalized tag rays. Polynomial coefficients are
# grouped in Z, converted to Bernstein coefficients times d!, and all later
# midpoint averages rounded down. Double precision only selects a split.
def tables(d):
    words=list(it.combinations_with_replacement(range(4),d))
    ix={w:i for i,w in enumerate(words)}
    mult=[math.prod(math.factorial(w.count(j)) for j in range(4)) for w in words]
    steps=[]
    for i in range(4):
        for j in range(4):
            seq=[]
            if i!=j:
                for k in range(1,d+1):
                    for a,w in enumerate(words):
                        if w.count(i)>=k:
                            q=list(w); q.remove(i); q.append(j)
                            seq.append((a,ix[tuple(sorted(q))]))
            steps.append(seq)
    return words,mult,steps

start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    header=[]
    def decl(typ,name,data):
        a=np.array(data)
        dims=''.join('['+str(s)+']' for s in a.shape)
        def fmt(x):
            if x.ndim==0: return str(int(x))
            return '{'+','.join(fmt(z) for z in x)+'}'
        header.append('static const '+typ+' '+name+dims+'='+fmt(a)+';')
    for d,bank in ((2,ds),(5,us)):
        w4,fac,steps=tables(d)
        w10=list(it.combinations_with_replacement(range(10),d))
        keys=[sum(atom[i] for i in w) for w in w10]
        P=np.array([[p.get(a,0) for a in keys] for p in bank],dtype=np.int64)
        P//=np.gcd.reduce(abs(P),axis=1)[:,None]
        # Absolute bound even if ALL coefficients collapse into a single tag.
        assert max(abs(P).sum(1))*math.factorial(d)*256 < 2**59
        decl("int","W"+str(d),w10)
        decl("int","P"+str(d),P)
        decl("int","F"+str(d),fac)
        look=np.full(1<<(3*4),-1)
        for j,w in enumerate(w4): look[sum(1<<(3*i) for i in w)]=j
        decl("int","L"+str(d),look)
        ss=max(map(len,steps))
        decl("int","S"+str(d),[r+[(-1,-1)]*(ss+1-len(r)) for r in steps])
    (path/"data.h").write_text('\n'.join(header))
    (path/"run.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <vector>
#include "data.h"
using LL=int64_t;
struct Net { int d; std::array<LL,56> b{}; };
using V=std::array<std::array<double,4>,4>;
int tag[10], first[10], local;
long long parts=0,passed=0,failed=0,nodes=0,reason[6]={};
bool timeout=false;
auto start=std::chrono::steady_clock::now();
template<int D,int K,int M,int C>
void root(std::vector<Net>& b,const int(&W)[K][D],const int(&P)[M][K],
          const int(&F)[C], const int* L){
  int ix[K];
  for(int k=0;k<K;k++){
    int key=0; for(int j:W[k])key+=1<<(3*tag[j]);
    ix[k]=L[key];
  }
  for(const auto& row:P){
    Net p; p.d=D;
    for(int k=0;k<K;k++)p.b[ix[k]]+=row[k];
    for(int k=0;k<C;k++)p.b[k]*=LL(F[k])*256;
    b.push_back(p);
  }
}
template<class Steps> void half(Net& p,const Steps& st){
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
    if(*mm.first>=0){reason[b[k].d]++;return true;}
    if(*mm.second>0){
      if(int(k)!=write)b[write]=b[k];
      write++;
    }
  }
  if(!write||depth>=48||local>14000)return false;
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
 if(timeout)return;
 if(10-i+groups<4)return;
 if(i<10){for(int j=0;j<std::min(4,groups+1);j++){
   tag[i]=j;rec(i+1,std::max(groups,j+1));
 }return;}
 std::vector<Net> b;root(b,W2,P2,F2,L2);root(b,W5,P5,F5,L5);
 V v{};for(int i=0;i<4;i++)v[i][i]=1;
 local=0;parts++;
 if(cover(std::move(b),v,0))passed++;
 else {if(!failed)std::copy(tag,tag+10,first);failed++;}
 if(parts%500==0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>195)
   timeout=true;
}
int main(){rec(0,0);
 printf("partitions %lld/34105; fully certified %lld; unresolved %lld; nodes %lld; exact leaves quadratic %lld, moment %lld\n",
 parts,passed,failed,nodes,reason[2],reason[5]);
 if(failed){printf("first unresolved tags: ");for(int a:first)printf("%d ",a);puts("");}
}
''')
    cc=next((shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x)),None)
    if cc is None:
        print("No C++ compiler; exact certificate generators only:",len(ds),len(us))
    else:
        cp=subprocess.run([cc,"-std=c++20","-O3","-o",str(path/"run"),str(path/"run.cpp")],
                          capture_output=True,text=True)
        if cp.returncode: print(cp.stderr[:2500])
        else:
            print("core",code,"quadratic and moment generators",len(ds),len(us),flush=True)
            print(subprocess.check_output([str(path/"run")],text=True,timeout=230),end="")
print("elapsed",round(time.monotonic()-start,1))
```
