```python
from functools import cache
from itertools import combinations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, time

@cache
def triang(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))

def geometry(n):
    rows=Counter()
    for T in triang(0,n-1):
        steps={e:256**(t+1) for t,e in enumerate(T)}
        def p(a,b): return arc(min(a,b),max(a,b))
        @cache
        def arc(a,b):
            if (a,b)==(0,n-1): return {1:1}
            if b==a+1: return {0:1}
            if (a,b) in steps: return {steps[a,b]:1}
            c,d=next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
            f=Counter()
            for g,h in ((p(a,c),p(b,d)),(p(a,d),p(b,c))):
                for i,x in g.items():
                    for j,y in h.items(): f[i+j-steps[c,d]]+=x*y
            return dict(f)
        for i,j in combinations(range(1,n-1),2):
            fs=[p(0,i),p(i,n-1),p(0,j),p(j,n-1)]
            # Canonicalize independent directions by permuting the internal
            # coordinates. Such permutations preserve labeled slice counts.
            decoded=[]
            for f in fs:
                g=[]
                for k,v in f.items():
                    a=[]
                    for _ in range(n-2):
                        x=(k+128)%256-128
                        a.append(x); k=(k-x)//256
                    assert not k
                    g.append((a,v))
                decoded.append(g)
            # Sort by column marginals; ties left in seed order are harmless.
            order=sorted(range(1,n-2),key=lambda d:tuple(tuple(sorted((a[d],v) for a,v in g)) for g in decoded))
            key=tuple(tuple(sorted((sum(a[d]*256**k for k,d in enumerate([0]+order)),v)
                                   for a,v in g)) for g in decoded)
            rows[key]+=1
        arc.cache_clear()
    out=[str(len(rows))]
    for quad,cnt in rows.items():
        out.append(str(cnt))
        for f in quad: out.append(str(len(f))+" "+" ".join(f"{k} {v}" for k,v in f))
    return "\n".join(out)+"\n"

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using V=__uint128_t;using I=__int128_t;using K=int64_t;
struct Hash{size_t operator()(K x)const{U z=U(x)*11400714819323198485ull;return z^(z>>31);}};
using Poly=unordered_map<K,U,Hash>;using Arc=vector<pair<K,U>>;
struct Geom{array<Arc,4> a;U count;};
vector<Geom> read(){
 int n;cin>>n;vector<Geom> G(n);
 for(auto&e:G){cin>>e.count;for(auto&a:e.a){int k;cin>>k;a.resize(k);for(auto &[x,v]:a)cin>>x>>v;}}
 return G;
}
constexpr int N=17;
using Row=array<array<U,N>,3>;
struct RH{size_t operator()(const Row&r)const{
 U h=0x9e3779b97f4a7c15ull;for(auto&v:r)for(U x:v)h=(h^(x+(h>>20)))*0x100000001b3ull;return h;}};
using Data=unordered_map<Row,U,RH>;
Poly mul(const Poly&f,const Arc&g){
 Poly out;out.reserve(f.size()*min<size_t>(g.size(),3)+1);
 for(auto [i,x]:f)for(auto [j,y]:g)out[i+j]+=x*y;return out;
}
bool lc(const array<U,N>&a){
 bool gap=false;for(int j=0;j<N;++j){
  if(j&&a[j-1]&&!a[j])gap=true;if(gap&&a[j])return false;
  if(j&&j+1<N&&V(a[j])*a[j]<V(a[j-1])*a[j+1])return false;
 }return true;
}
void norm(Row&r,int m){
 int lo=N,hi=0;U g=0,ds[3]={};
 for(int h=0;h<m;++h)for(int j=0;j<N;++j)if(U x=r[h][j]){
  lo=min(lo,j);hi=max(hi,j);ds[h]=gcd(ds[h],x);}
 for(int h=0;h<m;++h)g=gcd(g,ds[h]);int ref=0;while(!ds[ref])++ref;
 bool prop=true;
 for(int h=0;h<m;++h)if(ds[h])for(int j=lo;j<=hi;++j)
  if(V(r[h][j])*ds[ref]!=V(r[ref][j])*ds[h]){prop=false;break;}
 if(prop&&lc(r[ref])){r={};for(int h=0;h<m;++h)r[h][0]=ds[h]/g;return;}
 int d=hi-lo;
 for(int h=0;h<m;++h){
  for(int j=0;j<=d;++j)r[h][j]=r[h][j+lo]/g;
  fill(r[h].begin()+d+1,r[h].end(),0);}
 while(d){
  Row q{};bool ok=true;
  for(int h=0;h<m&&ok;++h){
   U prev=0;for(int j=0;j<=d;++j){
    if(r[h][j]<prev){ok=false;break;}q[h][j]=prev=r[h][j]-prev;}
   if(prev)ok=false;}
  if(!ok)break;r=q;--d;
 }
}
array<Data,2> records(const vector<Geom>&G,int r,int s){
 array<Data,2>D;
 for(auto&e:G){auto&a=e.a;int u=min(2,r),v=min(2,s);
  Poly base{{0,1}};
  for(int j=0;j<r-u;++j)base=mul(base,a[1]);for(int j=0;j<s-v;++j)base=mul(base,a[3]);
  for(int H=1;H<=2;++H){
   int l=max(0,H-s),m=min(H,r)-l+1;
   unordered_map<K,Row,Hash> tmp;
   for(int t=0;t<m;++t){int h=l+t;
    vector<int> f;int c[4]={h,u-h,H-h,v-H+h};
    for(int j=0;j<4;++j)for(int k=0;k<c[j];++k)f.push_back(j);
    sort(f.begin(),f.end(),[&](int i,int j){return a[i].size()<a[j].size();});
    Poly p=base;for(int j:f)p=mul(p,a[j]);
    for(auto [k,x]:p){int z=U(k)&255;assert(z<N);tmp[(k-z)/256][t][z]=x;}
   }
   for(auto &[k,row]:tmp){norm(row,m);D[H-1][row]+=e.count;}
  }
 }return D;
}
struct Info{Row r{};U ct,mass=0;int lo[3],hi[3],mask=0;unsigned pos=0,neg=0;bool wide=false;};
using Sign=tuple<int,unsigned,unsigned,bool>;
struct Group{vector<int> ids;U ct=0;};
struct Set{vector<Info>a;map<Sign,Group> gr;map<array<unsigned,3>,int> supports;};
Set prep(const Data&D,int m,const int*w,bool right){
 Set S;S.a.reserve(D.size());
 for(auto &[row,ct]:D){
  Info f{};f.ct=ct;array<unsigned,3> sp{};V mass=0;
  for(int h=0;h<m;++h){
   auto &p=row[right?m-1-h:h];f.lo[h]=N;f.hi[h]=-1;
   for(int j=0;j<N;++j)if(U x=p[j]){
    mass+=V(x)*w[h];assert(mass<(V(1)<<63));f.r[h][j]=x*w[h];
    f.lo[h]=min(f.lo[h],j);f.hi[h]=j;sp[h]|=1u<<j;f.mask|=1<<h;}}
  f.mass=U(mass);
  auto val=[&](int h,int j)->I{return (unsigned)j<N?f.r[h][j]:0;};
  for(int h=0;h<m;++h)for(int b=0;b<m;++b)if(sp[h]&&sp[b]){
   for(int k=0;k<=f.hi[b]+1-f.lo[h];++k){
    int lo=max(f.lo[h],f.lo[b]-k),hi=min(f.hi[h]+1,f.hi[b]+1-k);
    for(int t=lo;t<=hi;++t){
     I x=val(h,t)*val(b,t+k-1)-val(h,t-1)*val(b,t+k);
     if(k>=2){if(x<0)f.wide=true;continue;}
     unsigned bit=1u<<((right?h*m+b:b*m+h)+k*m*m);
     if(x<0)f.neg|=bit;else if(x>0)f.pos|=bit;}}}
  auto &g=S.gr[{f.mask,f.pos,f.neg,f.wide}];g.ids.push_back(S.a.size());g.ct+=ct;
  S.a.push_back(f);S.supports[sp]=1;
 }return S;
}
pair<V,V> mult256(V x,V y){
 U a=x,b=x>>64,c=y,d=y>>64;
 V p=V(a)*c,q=V(a)*d,r=V(b)*c,s=V(b)*d;
 V mid=(p>>64)+U(q)+U(r);
 return {s+(q>>64)+(r>>64)+(mid>>64),(mid<<64)|U(p)};
}
bool lower(U y,U x,U z){return V(y)*y<V(x)*z;}
bool lower(V y,V x,V z){return mult256(y,y)<mult256(x,z);}
template<class T>bool exact(const Info&l,const Info&r,int m){
 T a[2*N]={};int lo=2*N,hi=-1;
 for(int h=0;h<m;++h)if((l.mask&r.mask)>>h&1){
  int x=l.lo[h],y=l.hi[h],z=r.lo[h],w=r.hi[h];lo=min(lo,x+z);hi=max(hi,y+w);
  for(int i=x;i<=y;++i)for(int j=z;j<=w;++j)a[i+j]+=T(l.r[h][i])*r.r[h][j];}
 for(int t=lo+1;t<hi;++t)if(!a[t]||lower(a[t],a[t-1],a[t+1]))return false;
 return true;
}
void check(const Data&D,const Data&E,int r,int s,int H){
 int w[3]={},one[3]={1,1,1},m=0;
 auto C=[](int n,int k){return k==0?1:k==1?n:n*(n-1)/2;};
 for(int h=max(0,H-s);h<=min(r,H);++h)w[m++]=C(r,h)*C(s,H-h);
 auto L=prep(D,m,w,false),R=prep(E,m,one,true);
 for(auto &[x,_]:L.supports)for(auto &[y,__]:R.supports){
  U total=0;for(int h=0;h<m;++h)for(U b=x[h];b;b&=b-1)total|=U(y[h])<<__builtin_ctzll(b);
  assert(!(total&(total+(total&-total))));}
 U slices=0,mixed=0,pairs=0,big=0;
 for(auto &[u,A]:L.gr)for(auto &[v,B]:R.gr){
  auto [um,up,un,uw]=u;auto [vm,vp,vn,vw]=v;if(!(um&vm))continue;
  slices+=A.ct*B.ct;if(__builtin_popcount(um&vm)>1)mixed+=A.ct*B.ct;
  if(!uw&&!vw&&!(un&vp)&&!(up&vn))continue;
  pairs+=U(A.ids.size())*B.ids.size();
  for(int i:A.ids)for(int j:B.ids){auto &a=L.a[i],&b=R.a[j];bool ok;
   if(V(a.mass)*b.mass<=UINT64_MAX)ok=exact<U>(a,b,m);else{++big;ok=exact<V>(a,b,m);}
   if(!ok){cout<<"REDUCED FAILURE "<<r<<" "<<s<<" "<<H<<endl;
    for(auto p:{&a,&b})for(int h=0;h<m;++h){for(U x:p->r[h])cout<<x<<" ";cout<<endl;}exit(2);}
  }}
 cout<<r<<" "<<s<<" "<<H<<"  "<<slices<<" "<<mixed<<"  "<<D.size()<<" "<<E.size()<<" "<<pairs<<" "<<big<<endl;
}
int main(){auto G=read(),J=read();int r,s;
 while(cin>>r>>s){auto L=records(G,r,s),R=records(J,s,r);
  for(int H=1;H<=2;++H)check(L[H-1],R[H-1],r,s,H);}}
'''
with TemporaryDirectory() as d:
    exe=Path(d)/"sep"
    subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-o",str(exe)],
                   input=src.encode(),check=True)
    data=geometry(6)+geometry(8)
    jobs=[(3,2)]+[(r,s) for k in range(1,7) for r,s in ((7,k),(8,k),(k,8))]+[(7,7),(7,8),(8,7),(8,8)]
    t=time.monotonic()
    print("r s H  nonzero mixed  left/right reduced signatures fallback pairs wide-convolutions",flush=True)
    for r,s in jobs:
        left=262-(time.monotonic()-t)
        if left<2: break
        try:
            q=subprocess.run([exe],input=data+f"{r} {s}\n",text=True,stdout=subprocess.PIPE,timeout=left)
        except subprocess.TimeoutExpired as e:
            print("unfinished",r,s,e.stdout,flush=True)
            break
        print(q.stdout.rstrip(),"elapsed",round(time.monotonic()-t,1),flush=True)
        if q.returncode: break
```
