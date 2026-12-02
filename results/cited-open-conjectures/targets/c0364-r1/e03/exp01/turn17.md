```python
import ctypes as C, subprocess, tempfile, shutil, time
from pathlib import Path
from itertools import combinations as ch, combinations_with_replacement as cwr
from functools import lru_cache, reduce
from collections import Counter
from math import gcd
import numpy as np

start=time.monotonic()
src=r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
template<class K> struct Hash{
 size_t operator()(const K& x)const{uint64_t h=47;for(auto a:x)h=(h^unsigned(a))*1099511628211ULL;return h;}
};
using V=array<int,33>;
struct HV{V x{};vector<int> h;int deg=0;uint64_t mask=0;};
vector<HV> basis;
int dot(const V&a,const V&b){int z=0;for(int j=0;j<33;j++)z+=a[j]*b[j];return z;}
void mask(HV&a){a.mask=0;for(size_t j=0;j<a.h.size()&&j<64;j++)if(a.h[j])a.mask|=1ULL<<j;}
bool le(const HV&a,const HV&b,int s){
 if(a.deg>b.deg||(a.mask&~b.mask)||s*a.h.back()>s*b.h.back())return false;
 for(size_t j=0;j+1<a.h.size();j++)if(a.h[j]>b.h[j])return false;return true;
}
void cut(const V&r){
 vector<int> p,m,e;
 auto reg=[&](int i){int z=basis[i].h.back();(z>0?p:z<0?m:e).push_back(i);};
 for(size_t i=0;i<basis.size();i++){basis[i].h.push_back(dot(basis[i].x,r));mask(basis[i]);reg(i);}
 unordered_set<V,Hash<V>> seen;
 auto reduc=[&](const HV&v,const vector<int>&ids,int s){for(int i:ids)if(le(basis[i],v,s))return true;return false;};
 for(size_t i=0;i<basis.size();i++){
  int a=basis[i].h.back();if(!a)continue;size_t lim=a>0?m.size():p.size();
  for(size_t k=0;k<lim;k++){
   int j=a>0?m[k]:p[k];if(size_t(j)>=i)break;
   HV z;z.deg=basis[i].deg+basis[j].deg;assert(z.deg<100000);
   for(int t=0;t<33;t++)z.x[t]=basis[i].x[t]+basis[j].x[t];
   if(seen.size()>150000)seen.clear();if(!seen.insert(z.x).second)continue;
   z.h.resize(basis[i].h.size());
   for(size_t t=0;t<z.h.size();t++)z.h[t]=basis[i].h[t]+basis[j].h[t];
   int b=z.h.back(),s=b<0?-1:1;mask(z);
   if(reduc(z,e,s)||(b&&reduc(z,b>0?p:m,s)))continue;
   basis.push_back(std::move(z));reg(basis.size()-1);
  }
 }
 vector<int> ids=e;ids.insert(ids.end(),p.begin(),p.end());
 sort(ids.begin(),ids.end(),[](int a,int b){return basis[a].deg<basis[b].deg;});
 vector<HV>out;for(int i:ids){bool found=false;for(auto&u:out)if(le(u,basis[i],1)){found=true;break;}
  if(!found)out.push_back(std::move(basis[i]));}basis.swap(out);
}
extern "C" int hives(int m,const int*A,int*out){
 vector<V>rs(m);for(int i=0;i<m;i++)copy(A+33*i,A+33*i+33,rs[i].begin());
 for(int i=0;i<33;i++){HV u;u.x[i]=1;u.deg=1;u.h.assign(u.x.begin(),u.x.end());mask(u);basis.push_back(std::move(u));}
 while(!rs.empty()){
  long long lo=LLONG_MAX;int q=0;for(int j=0;j<(int)rs.size();j++){
   long long p=0,m=0;for(auto&u:basis){int v=dot(u.x,rs[j]);p+=v>0;m+=v<0;}
   if(p*m<lo){q=j;lo=p*m;}}
  cut(rs[q]);rs.erase(rs.begin()+q);
 }
 assert(basis.size()==1369);for(auto&u:basis){copy(u.x.begin(),u.x.end(),out);out+=33;}return basis.size();
}
using K=array<unsigned char,18>;using U=uint64_t;
struct Count{
 int l[7]{},m[7]{},v[7]{},a[7][7]{},u[7]{};
 U rec(int i,int j,int left,int upper,int width){
  if(i==7)return 1;
  if(j>i){if(left)return 0;for(int t=0;t<=i;t++)u[t]+=a[i][t];
   int w=i==6?0:v[i+1]-l[i+1];U s=rec(i+1,0,w,i==6?0:l[i]-l[i+1],w);
   for(int t=0;t<=i;t++)u[t]-=a[i][t];return s;}
  int hi=min({left,m[j]-u[j],upper-(width-left)});if(j)hi=min(hi,u[j-1]-u[j]);
  int lo=(j==i)?left:0;if(i==6)lo=max(lo,m[j]-u[j]);U ans=0;
  for(int t=lo;t<=hi;t++){a[i][j]=t;U z=rec(i,j+1,left-t,upper+(i?a[i-1][j]:0),width);
   assert(UINT64_MAX-ans>=z);ans+=z;}a[i][j]=0;return ans;
 }
 U run(K x){int c[7]{},s=0;for(int i=5;i>=0;i--){
  l[i]=l[i+1]+x[i];m[i]=m[i+1]+x[6+i];c[i]=c[i+1]+x[12+i];s+=l[i]+m[i]+c[i];}
  assert(s%7==0);for(int i=0;i<7;i++){v[i]=s/7-c[6-i];assert(v[i]>=l[i]);}
  int w=v[0]-l[0];return rec(0,0,w,w,w);}
};
struct Gen{K x{};vector<short>h;};
template<int N>int solve(int n,int m,const int*bv,const int*hh,int*res,int*out){
 using M=bitset<N>;assert(n<=N);
 vector<Gen>b(n);vector<vector<M>> ok(m);vector<int>used(m),mx(m),npos(m);
 for(int i=0;i<n;i++){for(int t=0;t<18;t++)b[i].x[t]=bv[18*i+t];b[i].h.resize(m);}
 for(int j=0;j<m;j++){for(int i=0;i<n;i++){int v=hh[j*n+i];assert(v>=0&&v<1000);
  b[i].h[j]=v;mx[j]=max(mx[j],v);npos[j]+=(v>0);}
  ok[j].resize(mx[j]+1);for(int i=0;i<n;i++)for(int h=b[i].h[j];h<=mx[j];h++)ok[j][h].set(i);}
 vector<Gen>g(1);g[0].h.assign(m,0);
 for(int t=0;t<m;t++){
  int f=-1;long long best=LLONG_MAX;for(int j=0;j<m;j++)if(!used[j]){
   long long z=0;for(auto&u:g)z+=!u.h[j];if(z*npos[j]<best){best=z*npos[j];f=j;}}
  used[f]=1;vector<Gen>o;unordered_set<K,Hash<K>>seen;
  for(auto&u:g){if(u.h[f]){o.push_back(std::move(u));continue;}
   for(auto&v:b)if(v.h[f]){K x;for(int a=0;a<18;a++){int w=u.x[a]+v.x[a];assert(w<255);x[a]=w;}
    if(!seen.insert(x).second)continue;M can=ok[f][v.h[f]-1];
    for(int j=0;can.any()&&j<m;j++){
     int h=u.h[j]+v.h[j]-used[j];assert(h>=0);if(h<mx[j])can&=ok[j][h];}
    if(can.any())continue;Gen w;w.x=x;w.h.resize(m);for(int j=0;j<m;j++){
     int a=u.h[j]+v.h[j];assert(a<32767);w.h[j]=a;}o.push_back(std::move(w));}}
  g.swap(o);assert(!g.empty());
 }
 U lo=UINT64_MAX;int count=0;for(auto&u:g){U f=Count().run(u.x);assert(f>0&&f<65536);
  res[f]++;if(f<lo){lo=f;for(int j=0;j<18;j++)out[j]=u.x[j];}count++;}
 return count;
}
extern "C" int gens(int n,int m,const int*b,const int*h,int*r,int*w){
 return n<=64?solve<64>(n,m,b,h,r,w):n<=128?solve<128>(n,m,b,h,r,w):solve<384>(n,m,b,h,r,w);
}
'''
tmp=tempfile.TemporaryDirectory()
p=Path(tmp.name); (p/'h.cpp').write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",str(p/'h.cpp'),"-o",str(p/'h.so')],check=True)
lib=C.CDLL(str(p/'h.so')); A32=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
lib.hives.argtypes=[C.c_int,A32,A32];lib.gens.argtypes=[C.c_int,C.c_int,A32,A32,A32,A32]
eye=np.eye(33,dtype=np.int32);zero=np.zeros(33,dtype=np.int32)
idx={(i,j):a for a,(i,j) in enumerate(((i,j) for i in range(7) for j in range(i+1) if (i,j)!=(6,6)),6)}
def v(i,j):return eye[idx[i,j]] if (i,j) in idx else zero
def sm(a):return sum(a,zero)
la=[sm(eye[i:6]) for i in range(7)]
mu=[sm(v(i,j) for i in range(7)) for j in range(7)]
nu=[la[i]+sm(v(i,j) for j in range(7)) for i in range(7)]
G=np.array(list(eye[:6])+[mu[i]-mu[i+1] for i in range(6)]+[nu[i]-nu[i+1] for i in reversed(range(6))])
q=[]
for i in range(1,7):
    for j in range(i+1):q.append(eye[i-1]+sm(v(i-1,t) for t in range(j))-sm(v(i,t) for t in range(j+1)))
    for j in range(1,i+1):q.append(sm(v(t,j-1) for t in range(i))-sm(v(t,j) for t in range(i+1)))
cuts=np.array(list(dict.fromkeys(tuple(r) for r in q if r.min()<0)),dtype=np.int32)
V=np.empty((1369,33),dtype=np.int32);assert lib.hives(len(cuts),cuts,V)==1369
Q=np.vstack((eye,cuts));Y=V@G.T
@lru_cache(None)
def LR(l,m,n):
    if sum(l)+sum(m)!=sum(n) or any(a>b for a,b in zip(l,n)):return 0
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    u=[0]*len(n);tab={}
    def rec(k):
        if k==len(cells):return 1
        i,j=cells[k];s=0
        for a in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),len(n)-1))+1):
            if u[a]==m[a] or (a and u[a]==u[a-1]):continue
            u[a]+=1;tab[i,j]=a;s+=rec(k+1);del tab[i,j];u[a]-=1
        return s
    return rec(0)
H=list(np.eye(18,dtype=np.int32))
for r in range(1,7):
    ss=list(ch(range(7),r));ps={s:tuple(a-i for i,a in reversed(list(enumerate(s)))) for s in ss}
    for a in ss:
        for b in ss:
            for c in ss:
                if LR(ps[a],ps[b],ps[c])==1:
                    H.append(tuple(7*sum(i<h for i in z)-h*r for z in (a,b,tuple(6-i for i in c)) for h in range(1,7)))
H=np.array(H,dtype=np.int32);hy=np.ascontiguousarray(Y@H.T);assert hy.min()==0
atoms=[]
for i in sorted(range(len(Y)),key=lambda i:(int(sum(Y[i])),tuple(Y[i]))):
    if not any((Y[j]<=Y[i]).all() and (hy[j]<=hy[i]).all() for j in atoms):atoms.append(i)
B=Y[atoms];ht=np.ascontiguousarray(hy[atoms].T);assert len(B)==360
def bits(row):return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def ids(z):
    while z:
        a=z&-z;yield a.bit_length()-1;z-=a
def prim(x):
    g=reduce(gcd,x,0) or 1
    return tuple(a//g for a in x)
def rank(rr):
    p={}
    for v in rr:
        for i in range(len(v)):
            if not v[i]:continue
            if i not in p:p[i]=v;break
            u=p[i];g=gcd(u[i],v[i]);a,b=u[i]//g,v[i]//g
            v=prim(tuple(a*x-b*y for x,y in zip(v,u)))
    return len(p)
kr=[tuple(int(r[idx[i,j]]-r[idx[i,0]]-r[idx[6,j]]+r[idx[6,0]]) for i in range(1,6) for j in range(1,i+1)) for r in Q]
rz=[bits(r>0) for r in Q@V.T];hz=[bits(r>0) for r in ht]
masks=[s for k in range(1,7) for s in ch(range(1,7),k)]
def arms(a):
    gz=[bits(r>0) for r in a.T];out={}
    for j in range(3):
        for s in masks:
            z=(1<<len(a))-1
            for i in range(1,7):
                if i not in s:z&=~gz[6*j+i-1]
            out[j,s]=z
    return out
a1,a2=arms(Y),arms(B)
todo=[]
for T in cwr(masks,3):
    dual=tuple(sorted((tuple(sorted(7-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T>dual:continue
    ix=tuple(6*j+h-1 for j,s in enumerate(T) for h in s)
    am=a2[0,T[0]]&a2[1,T[1]]&a2[2,T[2]]
    if any(not(am&hz[j]) for j in ix) or any(not(am&z) for z in hz[18:]):continue
    cm=a1[0,T[0]]&a1[1,T[1]]&a1[2,T[2]]
    d=15-rank(r for z,r in zip(rz,kr) if not cm&z)
    if 3<=d<=7:todo.append((d,len(ix),T,am,1+(T!=dual)))
todo.sort()
def triple(x):
    a,b,c=[tuple(sum(x[6*j+i:6*j+6]) for i in range(7)) for j in range(3)]
    t,r=divmod(sum(a+b+c),7);assert not r
    return a,b,tuple(t-z for z in reversed(c))
stats=Counter();tot=Counter();rep=Counter();wit={};R=np.zeros(65536,dtype=np.int32)
for t,(d,k,T,am,m) in enumerate(todo):
    if time.monotonic()-start>267:
        print("stopped before",t,(d,k,T),flush=True);break
    pos={w:j for j,z in enumerate(hz) if (w:=am&z)}
    keep=[]
    for z in sorted(pos,key=int.bit_count):
        if not any(w&z==w for w in keep):keep.append(z)
    fi=[pos[z] for z in keep];ai=list(ids(am))
    w=np.zeros(18,dtype=np.int32)
    count=lib.gens(len(ai),len(fi),np.ascontiguousarray(B[ai]),np.ascontiguousarray(ht[np.ix_(fi,ai)]),R,w)
    fs=np.flatnonzero(R);assert R[fs].sum()==count
    f=int(fs[0]);R[fs]=0;stats[d,f]+=m;tot[d]+=m*count;rep[d]+=1
    if d not in wit or f<wit[d][0]:
        abc=triple(tuple(map(int,w)));assert LR(*abc)==f
        wit[d]=f,T,abc;print("minimum",d,wit[d],flush=True)
    if f<=3:
        abc=triple(tuple(map(int,w)));print("CANDIDATE",d,T,abc,f,LR(*(tuple(2*i for i in a) for a in abc)),flush=True);break
    if (t+1)%1000==0:print("processed",t+1,"seconds",round(time.monotonic()-start,1),flush=True)
print("completed reps",dict(rep),"face minima",sorted(stats.items()),"generator totals",sorted(tot.items()),"witnesses",wit)
tmp.cleanup()
```
