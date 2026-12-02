```python
import ctypes as C, subprocess, tempfile, shutil, time
from pathlib import Path
from itertools import combinations as ch, combinations_with_replacement as cwr
from functools import reduce, lru_cache
from collections import Counter
from math import gcd
import numpy as np

start=time.monotonic()
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <unordered_set>
#include <vector>
using namespace std;
template<class T>struct Hash{size_t operator()(const T&x)const{uint64_t h=47;for(auto a:x)h=(h^unsigned(a))*1099511628211ULL;return h;}};
using V=array<int,33>;
struct HV{V x{};vector<int>h;int deg=0;uint64_t mask=0;};
int dot(const V&a,const V&b){int z=0;for(int j=0;j<33;j++)z+=a[j]*b[j];return z;}
void mask(HV&a){a.mask=0;for(size_t j=0;j<a.h.size()&&j<64;j++)if(a.h[j])a.mask|=1ULL<<j;}
bool le(const HV&a,const HV&b,int s){
 if(a.deg>b.deg||(a.mask&~b.mask)||s*a.h.back()>s*b.h.back())return false;
 for(size_t j=0;j+1<a.h.size();j++)if(a.h[j]>b.h[j])return false;return true;
}
void cut(vector<HV>&B,const V&r){
 vector<int> p,m,e;
 auto reg=[&](int i){int z=B[i].h.back();(z>0?p:z<0?m:e).push_back(i);};
 for(size_t i=0;i<B.size();i++){B[i].h.push_back(dot(B[i].x,r));mask(B[i]);reg(i);}
 unordered_set<V,Hash<V>>seen;
 auto reduc=[&](const HV&v,const vector<int>&ids,int s){for(int i:ids)if(le(B[i],v,s))return true;return false;};
 for(size_t i=0;i<B.size();i++){
  int a=B[i].h.back();if(!a)continue;size_t lim=a>0?m.size():p.size();
  for(size_t k=0;k<lim;k++){int j=a>0?m[k]:p[k];if(size_t(j)>=i)break;
   HV z;z.deg=B[i].deg+B[j].deg;assert(z.deg<100000);
   for(int t=0;t<33;t++)z.x[t]=B[i].x[t]+B[j].x[t];
   if(seen.size()>150000)seen.clear();if(!seen.insert(z.x).second)continue;
   z.h.resize(B[i].h.size());for(size_t t=0;t<z.h.size();t++)z.h[t]=B[i].h[t]+B[j].h[t];
   int b=z.h.back(),s=b<0?-1:1;mask(z);
   if(reduc(z,e,s)||(b&&reduc(z,b>0?p:m,s)))continue;
   B.push_back(std::move(z));reg(B.size()-1);
  }
 }
 vector<int> ids=e;ids.insert(ids.end(),p.begin(),p.end());
 sort(ids.begin(),ids.end(),[&](int a,int b){return B[a].deg<B[b].deg;});
 vector<HV>out;for(int i:ids){bool found=false;for(auto&u:out)if(le(u,B[i],1)){found=true;break;}
  if(!found)out.push_back(std::move(B[i]));}B.swap(out);
}
extern "C" int hives(int m,const int*A,int*out){
 vector<HV>B;vector<V>rs(m);for(int i=0;i<m;i++)copy(A+33*i,A+33*i+33,rs[i].begin());
 for(int i=0;i<33;i++){HV u;u.x[i]=1;u.deg=1;u.h.assign(u.x.begin(),u.x.end());mask(u);B.push_back(std::move(u));}
 while(!rs.empty()){
  long long lo=LLONG_MAX;int q=0;for(int j=0;j<(int)rs.size();j++){
   long long p=0,m=0;for(auto&u:B){int v=dot(u.x,rs[j]);p+=v>0;m+=v<0;}
   if(p*m<lo){q=j;lo=p*m;}}
  cut(B,rs[q]);rs.erase(rs.begin()+q);
 }
 assert(B.size()==1369);for(auto&u:B){copy(u.x.begin(),u.x.end(),out);out+=33;}return B.size();
}
using K=array<unsigned char,18>;using U=uint64_t;
struct Count{
 int l[7]{},m[7]{},v[7]{},a[7][7]{},u[7]{},w[7]{},suf[8]{};
 U rec(int i,int j,int left,int upper){
  if(i==6){
   int total=0,above=l[5]-l[6];
   for(int t=0;t<7;t++){int e=m[t]-u[t];total+=e;
    if(total>above||(t&&e>u[t-1]-u[t]))return 0;above+=a[5][t];}
   return total==w[6];
  }
  if(j>i){
   if(left)return 0;for(int t=0;t<=i;t++)u[t]+=a[i][t];
   U z=rec(i+1,0,w[i+1],l[i]-l[i+1]);
   for(int t=0;t<=i;t++)u[t]-=a[i][t];return z;
  }
  int hi=min({left,m[j]-u[j],upper-(w[i]-left)});
  if(j)hi=min(hi,u[j-1]-u[j]);
  int lo=max(j==i?left:0,m[j]-u[j]-suf[i+1]);
  U sum=0;
  for(int t=lo;t<=hi;t++){a[i][j]=t;U z=rec(i,j+1,left-t,upper+(i?a[i-1][j]:0));assert(UINT64_MAX-sum>=z);sum+=z;}
  a[i][j]=0;return sum;
 }
 U run(const K&x){
  int order[3]={0,1,2},c[7]{},s=0,amt[3]{};
  for(int j=0;j<3;j++)for(int i=0;i<6;i++)amt[j]+=(i+1)*x[6*j+i];
  // Minimize the number of tableau entries using the invariant's three factors.
  if(amt[0]<amt[order[1]])swap(order[0],order[1]);
  if(amt[2]<amt[order[1]])swap(order[2],order[1]);
  for(int i=5;i>=0;i--){
   l[i]=l[i+1]+x[6*order[0]+i];m[i]=m[i+1]+x[6*order[1]+i];c[i]=c[i+1]+x[6*order[2]+i];s+=l[i]+m[i]+c[i];}
  assert(s%7==0);for(int i=6;i>=0;i--){v[i]=s/7-c[6-i];w[i]=v[i]-l[i];assert(w[i]>=0);suf[i]=suf[i+1]+w[i];}
  return rec(0,0,w[0],w[0]);
 }
};
struct Gen{K x{};vector<short>h;};
struct Word{int j;int slack;};
template<int NW>int solve(int n,int m,const int*bv,const int*hh,int*res,int*out){
 using M=array<U,NW>;assert(n<=64*NW);
 vector<Gen>b(n);vector<vector<M>> ok(m);vector<int>used(m),mx(m),npos(m),zeros(m,1);
 for(int i=0;i<n;i++){for(int t=0;t<18;t++)b[i].x[t]=bv[18*i+t];b[i].h.resize(m);}
 for(int j=0;j<m;j++){for(int i=0;i<n;i++){int v=hh[j*n+i];assert(v>=0&&v<1000);
  b[i].h[j]=v;mx[j]=max(mx[j],v);npos[j]+=(v>0);}
  ok[j].resize(mx[j]+1);for(int i=0;i<n;i++)for(int h=b[i].h[j];h<=mx[j];h++)ok[j][h][i/64]|=U(1)<<(i%64);}
 vector<Gen>g(1);g[0].h.assign(m,0);vector<Word>active;active.reserve(m);
 while(true){
  int f=-1;long long best=LLONG_MAX;for(int j=0;j<m;j++)if(!used[j]){
   if(!zeros[j]){used[j]=1;continue;}
   long long z=1LL*zeros[j]*npos[j];if(z<best){best=z;f=j;}}
  if(f<0)break;
  used[f]=1;vector<Gen>o;unordered_set<K,Hash<K>>seen;
  for(auto&u:g){if(u.h[f]){o.push_back(std::move(u));continue;}
   active.clear();for(int j=0;j<m;j++)if(j!=f&&u.h[j]-used[j]<mx[j])active.push_back({j,u.h[j]-used[j]});
   for(auto&v:b)if(v.h[f]){K x;for(int a=0;a<18;a++){int w=u.x[a]+v.x[a];assert(w<255);x[a]=w;}
    if(!seen.insert(x).second)continue;M can=ok[f][v.h[f]-1];U any=0;for(U s:can)any|=s;
    for(Word vj:active){
     if(!any)break;int j=vj.j,h=vj.slack+v.h[j];assert(h>=0);if(h>=mx[j])continue;
     any=0;const M&row=ok[j][h];for(int c=0;c<NW;c++)any|=(can[c]&=row[c]);
    }
    if(any)continue;Gen w;w.x=x;w.h.resize(m);for(int j=0;j<m;j++){
     int a=u.h[j]+v.h[j];assert(a<32767);w.h[j]=a;}o.push_back(std::move(w));}}
  g.swap(o);assert(!g.empty());fill(zeros.begin(),zeros.end(),0);
  for(auto&u:g)for(int j=0;j<m;j++)zeros[j]+=!u.h[j];
 }
 U lo=UINT64_MAX;int count=0;for(auto&u:g){U f=Count().run(u.x);assert(f>0&&f<65536);
  res[f]++;if(f<lo){lo=f;for(int j=0;j<18;j++)out[j]=u.x[j];}count++;}
 return count;
}
extern "C" int gens(int n,int m,const int*b,const int*h,int*r,int*w){
 return n<=64?solve<1>(n,m,b,h,r,w):n<=128?solve<2>(n,m,b,h,r,w):n<=192?solve<3>(n,m,b,h,r,w):n<=256?solve<4>(n,m,b,h,r,w):solve<6>(n,m,b,h,r,w);
}
'''
tmp=tempfile.TemporaryDirectory();p=Path(tmp.name);(p/'h.cpp').write_text(src)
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
    @lru_cache(None)
    def row(i,u,prev):
        if i==len(n):return int(u==m)
        w=n[i]-l[i];gap=l[i-1]-l[i] if i else w;cnt=[0]*len(n)
        def letters(j,left,upper):
            if j>i:return 0 if left else row(i+1,tuple(a+b for a,b in zip(u,cnt)),tuple(cnt))
            hi=min(left,m[j]-u[j],upper-(w-left))
            if j:hi=min(hi,u[j-1]-u[j])
            lo=left if j==i else 0
            if i==len(n)-1:lo=max(lo,m[j]-u[j])
            ans=0
            for cnt[j] in range(lo,hi+1):ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0;return ans
        return letters(0,w,gap)
    return row(0,(0,)*len(n),(0,)*len(n))
H=list(np.eye(18,dtype=np.int32))
for r in range(1,7):
    ss=list(ch(range(7),r));ps={s:tuple(a-i for i,a in reversed(list(enumerate(s)))) for s in ss}
    for a in ss:
        for b in ss:
            for c in ss:
                if LR(ps[a],ps[b],ps[c])==1:
                    H.append(tuple(7*sum(i<h for i in z)-h*r for z in (a,b,tuple(6-i for i in c)) for h in range(1,7)))
hy=np.ascontiguousarray(Y@np.array(H,dtype=np.int32).T);assert hy.min()==0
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
a1,a2=arms(Y),arms(B);todo=[]
for T in cwr(masks,3):
    dual=tuple(sorted((tuple(sorted(7-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T>dual:continue
    ix=tuple(6*j+h-1 for j,s in enumerate(T) for h in s)
    am=a2[0,T[0]]&a2[1,T[1]]&a2[2,T[2]]
    if any(not(am&hz[j]) for j in ix) or any(not(am&z) for z in hz[18:]):continue
    cm=a1[0,T[0]]&a1[1,T[1]]&a1[2,T[2]]
    d=15-rank(r for z,r in zip(rz,kr) if not cm&z)
    if 8<=d<=12:todo.append((d,len(ix),T,am,1+(T!=dual)))
todo.sort()
def triple(x):
    a,b,c=[tuple(sum(x[6*j+i:6*j+6]) for i in range(7)) for j in range(3)]
    t,r=divmod(sum(a+b+c),7);assert not r
    return a,b,tuple(t-z for z in reversed(c))
stats=Counter();tot=Counter();rep=Counter();wit={};R=np.zeros(65536,dtype=np.int32)
print("target reps",sorted(Counter(t[0] for t in todo).items()),flush=True)
for t,(d,k,T,am,m) in enumerate(todo):
    if time.monotonic()-start>258:
        print("stopped before",t,(d,k,T),flush=True);break
    pos={w:j for j,z in enumerate(hz) if (w:=am&z)};keep=[]
    for z in sorted(pos,key=int.bit_count):
        if not any(w&z==w for w in keep):keep.append(z)
    fi=[pos[z] for z in keep];ai=list(ids(am));w=np.zeros(18,dtype=np.int32)
    count=lib.gens(len(ai),len(fi),np.ascontiguousarray(B[ai]),np.ascontiguousarray(ht[np.ix_(fi,ai)]),R,w)
    fs=np.flatnonzero(R);assert R[fs].sum()==count
    f=int(fs[0]);R[fs]=0;stats[d,f]+=m;tot[d]+=m*count;rep[d]+=1
    if d not in wit or f<wit[d][0]:
        abc=triple(tuple(map(int,w)));assert LR(*abc)==f
        wit[d]=f,T,abc;print("minimum",d,wit[d],flush=True)
    if f<=3:
        abc=triple(tuple(map(int,w)));print("CANDIDATE",d,T,abc,f,LR(*(tuple(2*i for i in a) for a in abc)),flush=True);break
    if (t+1)%300==0:print("processed",t+1,"seconds",round(time.monotonic()-start,1),flush=True)
print("completed reps",dict(rep),"face minima",sorted(stats.items()),"generator totals",sorted(tot.items()),"witnesses",wit)
tmp.cleanup()
```
