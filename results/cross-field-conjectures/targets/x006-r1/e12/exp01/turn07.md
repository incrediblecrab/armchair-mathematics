```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
import hashlib, shutil, subprocess
import numpy as np

# Rebuild the closure from the guaranteed clean reference states, rather
# than from all the histories of each reference word. Export targets so
# a separate verifier can check coverage without trusting Pareto pruning.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using P=array<int,10>;
using F=vector<P>;
struct R{F f; P lo;};
const int mag[]={0,1,2,5};
bool le(const P&a,const P&b){
 for(int i=0;i<10;i++)if(a[i]>b[i])return false;
 return true;
}
R wrap(F h){
 sort(h.begin(),h.end());h.erase(unique(h.begin(),h.end()),h.end());
 int n=0;
 for(unsigned k=0;k<h.size();k++){
  bool hit=false;
  for(int l=0;l<n;l++)if(le(h[l],h[k])){hit=true;break;}
  if(!hit)h[n++]=h[k];
 }
 h.resize(n);
 if(h.empty()){cerr<<"empty uniform frontier; not a counterexample\n";exit(6);}
 P lo=h[0];
 for(auto&p:h)for(int k=0;k<10;k++)lo[k]=min(lo[k],p[k]);
 return {move(h),lo};
}
bool covers(const R&h,const R&r){
 if(!le(h.lo,r.lo))return false;
 for(const auto&v:r.f){
  bool hit=false;
  for(const auto&u:h.f)if(le(u,v)){hit=true;break;}
  if(!hit)return false;
 }
 return true;
}
P origin(){
 P p{};for(int i=0;i<8;i++)p[i]=-4*mag[i%4];return p;
}
R pool_step(const R&r,int j,bool balanced=false){
 int sg=j<16?1:-1;F h;
 for(const auto&u:r.f)for(int w=0;w<(balanced?3:4);w++){
  int a=(balanced&&w==2&&sg==1)?3:w;
  P p{};
  for(int i=0;i<2;i++){
   int k=(i==0?j/4:j)%4,z=sg*mag[k]*(1-4*(a==i));
   for(int t=0;t<4;t++)p[4*i+t]=u[4*i+max(t,(z>0?k:0))]+z;
  }
  for(int i=2;i<4;i++)p[i+6]=u[i+6]+sg*(1-4*(a==i));
  if(p[0]>0||p[4]>0||max(p[8],p[9])>4)continue;
  if(balanced&&p[8]>p[9])swap(p[8],p[9]);
  h.push_back(p);
 }
 return wrap(move(h));
}
R enter_bridge(const R&r,int s){
 F out;
 for(const auto&u:r.f)for(int a=0;a<4;a++){
  P p{};
  for(int i=0;i<2;i++){
   int b=max(0,s*(1-4*(a==i))),d=u[4*i+3]+20;
   for(int k=0;k<4;k++){
    int numerator=b*d+(4-b)*u[4*i+k];
    if(numerator%4)exit(8);
    p[4*i+k]=numerator/4;
   }
  }
  for(int i=2;i<4;i++)p[i+6]=u[i+6]+max(0,s*(1-4*(a==i)));
  if(p[0]<=0&&p[4]<=0&&max(p[8],p[9])<=4)out.push_back(p);
 }
 return wrap(move(out));
}
int main(int argc,char**argv){
 R z=wrap({origin()});vector<R> raw={z},lib;
 for(unsigned t=0;t<raw.size();t++)for(int k=0;k<32;k++){
  int j=k<16?31-k:k-16;R h=pool_step(raw[t],j,true);
  if(none_of(raw.begin(),raw.end(),[&](const R&r){return covers(h,r);}))
   raw.push_back(move(h));
 }
 for(unsigned i=0;i<raw.size();i++){
  bool skip=false;
  for(unsigned k=0;k<raw.size();k++)if(k!=i&&covers(raw[i],raw[k])&&
   (k<i||!covers(raw[k],raw[i]))){skip=true;break;}
  if(skip)continue;
  F h=raw[i].f;
  for(auto p:raw[i].f){swap(p[8],p[9]);h.push_back(p);}
  lib.push_back(wrap(move(h)));
 }
 const int C=lib.size();if(C!=168)return 2;
 vector<int> idx;
 for(int k=0;k<C;k++)idx.push_back(k);
 auto resort=[&](){stable_sort(idx.begin(),idx.end(),[&](int a,int b){
  return lib[a].f.size()<lib[b].f.size();});};
 auto match=[&](const R&h){for(int k:idx)if(covers(h,lib[k]))return k;return -1;};
 auto insert=[&](R h){
  int k=match(h);if(k>=0)return k;
  if(lib.size()>=20000){cerr<<"library cap; not a counterexample\n";exit(7);}
  k=lib.size();lib.push_back(move(h));idx.push_back(k);return k;};
 resort();int initial=match(z);if(initial<0)return 3;
 vector<array<int,32>> edges(C);vector<int> bridges;
 for(int i=0;i<C;i++)for(int j=0;j<32;j++){
  edges[i][j]=match(pool_step(lib[i],j));if(edges[i][j]<0)return 4;
 }
 for(int i=0;i<C;i++)for(int s:{-1,1})
  bridges.push_back(insert(enter_bridge(lib[i],s)));
 int roots=lib.size()-C;resort();
 for(int i=C;i<(int)lib.size();i++){
  if(i%128==0)resort();
  array<int,32> row;
  for(int k=0;k<32;k++){
   int j=(k+16)%32;row[j]=insert(pool_step(lib[i],j));
  }
  edges.push_back(row);
 }
 ofstream f(argv[1]);f<<C<<" "<<lib.size()<<" "<<initial<<"\n";
 for(auto&r:lib){
  f<<r.f.size()<<"\n";
  for(auto&p:r.f){for(int x:p)f<<x<<" ";f<<"\n";}
 }
 for(int i:bridges)f<<i<<" ";f<<"\n";
 for(auto&row:edges){for(int x:row)f<<x<<" ";f<<"\n";}
 cout<<"raw/clean "<<raw.size()<<"/"<<C<<" exceptional roots "<<roots
     <<" exceptional nodes "<<lib.size()-C<<"\n";
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"bridge.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",
                    str(p/"bridge.cpp"),"-o",str(p/"bridge")],check=True)
    subprocess.run([str(p/"bridge"),str(p/"cert")],check=True,timeout=140)
    data=np.fromstring((p/"cert").read_bytes(),dtype=np.int64,sep=" ")

C,L,initial=map(int,data[:3]); at=3; lib=[]
for _ in range(L):
    n=int(data[at]); at+=1
    assert n>0
    lib.append(data[at:at+10*n].reshape(n,10))
    at+=10*n
bridges=data[at:at+2*C].reshape(C,2); at+=2*C
edges=data[at:].reshape(L,32)
assert (0<=edges).all() and (edges<L).all() and (edges[:C]<C).all()
assert (0<=bridges).all() and (bridges<L).all() and 0<=initial<C

K=(0,1,2,5)
# Direct maxima from the repair definition. A nonpositive exceptional
# deficit slope attains its maximum at zero. For positive slope b, the
# maximum is at q=max(r,k), and the unbounded tail has slope b-4<0.
@lru_cache(None)
def offsets(r,b):
    ans=[]
    for k in K:
        v=max(b*t-4*max(6*k,6*r,t if b else 0) for t in range(31))
        assert v%6==0 and v//6==-(4-b)*max(k,r)
        ans.append(v//6)
    return tuple(ans)
def profile(d,r,b):
    return tuple(d+y for y in offsets(r,b))

catalog={}
for b in (0,1,3):
    for r in K:
        o=offsets(r,b)
        catalog.setdefault(tuple(x-o[0] for x in o),[]).append((r,b))
xs=(0,1,-1,2,-2,5,-5)
observed=set()
for f in lib:
    observed.update(tuple(map(int,p)) for p in f[:,:4])
    observed.update(tuple(map(int,p)) for p in f[:,4:8])
for p0 in observed:
    key=tuple(y-p0[0] for y in p0)
    assert key in catalog
    for r,b in catalog[key]:
        d=p0[0]-offsets(r,b)[0]
        for x in xs:
            for e in (0,1):
                z=x*(1-4*e); h=max(0,-x if e else x)
                assert profile(d+z,max(r,h),b)==tuple(
                    z+p0[K.index(max(k,h))] for k in K)

def check(h,target):
    # No sorting, pruning, or existential choice of a single target state.
    # All target states must each have a fair labeled one-step witness.
    ok=(h[:,0]<=0)&(h[:,4]<=0)&(h[:,8]<=4)&(h[:,9]<=4)
    h=h[ok]
    assert len(h) and np.all(np.any(np.all(h[:,None,:]<=target[None,:,:],axis=2),axis=0))
check(np.array([[0,-4,-8,-20,0,-4,-8,-20,0,0]]),lib[initial])
rootw=0
for j in range(C):
    f=lib[j]
    for si,s in enumerate((-1,1)):
        hs=[]
        for a in range(4):
            h=np.empty_like(f)
            for i in range(2):
                b=max(0,s*(1-4*(a==i)))
                for t,p0 in enumerate(f[:,4*i:4*i+4]):
                    d=int(p0[-1])+20;r=(d-int(p0[0]))//4
                    assert r in K and tuple(p0)==profile(d,r,0)
                    h[t,4*i:4*i+4]=profile(d,r,b)
            for i in (2,3):
                h[:,6+i]=f[:,6+i]+max(0,s*(1-4*(a==i)))
            hs.append(h)
        target=lib[bridges[j,si]]
        check(np.concatenate(hs),target)
        rootw+=len(target)

indices=np.tile(np.arange(10),(32,4,1))
deltas=np.zeros_like(indices)
for j in range(32):
    s=1 if j<16 else -1
    col=(s*K[(j//4)%4],s*K[j%4],s,s)
    for a in range(4):
        for i,x in enumerate(col):
            z=x*(1-4*(a==i))
            if i>=2:
                deltas[j,a,6+i]=z
                continue
            h=max(0,-x if a==i else x)
            for t,k in enumerate(K):
                indices[j,a,4*i+t]=4*i+K.index(max(k,h))
                deltas[j,a,4*i+t]=z
witnesses=[0,0]
for i,f in enumerate(lib):
    for j in range(32):
        h=(f[:,indices[j]]+deltas[j]).reshape(-1,10)
        target=lib[edges[i,j]]
        check(h,target)
        witnesses[int(i>=C)]+=len(target)
print("independently verified initial state; ordinary/bridge/post edges",
      32*C,2*C,32*(L-C))
print("target-state witnesses ordinary/bridge/post",witnesses[0],rootw,witnesses[1])
print("post edges to clean/exceptional",int((edges[C:]<C).sum()),int((edges[C:]>=C).sum()))
print("stored states clean/post",sum(map(len,lib[:C])),sum(map(len,lib[C:])),
      "distinct scalar profiles",len(observed))
print("certificate SHA256 (serialized integers as little-endian int32)",
      hashlib.sha256(data.astype("<i4").tobytes()).hexdigest())
```
