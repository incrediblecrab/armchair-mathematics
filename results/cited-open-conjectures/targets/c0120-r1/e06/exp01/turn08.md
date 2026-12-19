```python
from functools import cache
from itertools import combinations
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, time, zlib, base64

# Native sparse Ptolemy arithmetic. All four exponents on the input side
# of a quadrilateral remain distinct: z occupies the low signed-base-256
# digit, and each other seed diagonal has its own digit.
@cache
def triang(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))
def geometry(n):
    rows=[]
    for T in triang(0,n-1):
        steps={e:256**(t+1) for t,e in enumerate(T)}
        def p(a,b): return arc(min(a,b),max(a,b))
        @cache
        def arc(a,b):
            if (a,b)==(0,n-1): return {1:1}
            if b==a+1: return {0:1}
            if (a,b) in steps: return {steps[a,b]:1}
            c,d=next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
            f={}
            for g,h in ((p(a,c),p(b,d)),(p(a,d),p(b,c))):
                for i,x in g.items():
                    for j,y in h.items():
                        k=i+j-steps[c,d]
                        f[k]=f.get(k,0)+x*y
            return f
        for i,j in combinations(range(1,n-1),2):
            rows.append(tuple(tuple(sorted(f.items())) for f in
                              (p(0,i),p(i,n-1),p(0,j),p(j,n-1))))
        arc.cache_clear()
    return rows

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using U=uint64_t; using V=__uint128_t; using I=__int128_t;
using Big=boost::multiprecision::uint256_t;
using K=int64_t;
struct Hash{size_t operator()(K x)const{U z=(U)x*11400714819323198485ull;return z^(z>>31);}};
using Poly=unordered_map<K,U,Hash>;
using Arc=vector<pair<K,U>>;
using G=array<Arc,4>;
constexpr int N=17;
struct Row{
 U a[3][N]={};
 bool operator==(const Row& b)const{return equal(&a[0][0],&a[0][0]+3*N,&b.a[0][0]);}
};
struct RH{size_t operator()(const Row&r)const{
 U h=0x9e3779b97f4a7c15ull;
 for(auto&v:r.a)for(U x:v)h=(h^(x+(h>>20)))*0x100000001b3ull;
 return h;
}};
using Data=unordered_map<Row,U,RH>;
struct Geom{G g;U copies;};
vector<Geom> read(){
 int n;cin>>n;vector<Geom> out(n);
 for(auto &e:out){cin>>e.copies;for(auto &a:e.g){
  int k;cin>>k;a.resize(k);for(auto &[x,v]:a)cin>>x>>v;
 }}return out;
}
Poly mul(const Poly&f,const Arc&g){
 Poly out;out.reserve(f.size()*min<size_t>(g.size(),3)+1);
 for(auto [i,x]:f)for(auto [j,y]:g)out[i+j]+=x*y;
 return out;
}
bool lc(const U*a,int d){
 bool gap=false;for(int j=0;j<=d;++j){
  if(j&&a[j-1]&&!a[j])gap=true;
  if(gap&&a[j])return false;
  if(j&&j<d&&V(a[j])*a[j]<V(a[j-1])*a[j+1])return false;
 }return true;
}
void normalize(Row&r,int m){
 int lo=N,hi=0;U g=0,ds[3]={};
 for(int h=0;h<m;++h)for(int j=0;j<N;++j)if(U x=r.a[h][j]){
  lo=min(lo,j);hi=max(hi,j);ds[h]=gcd(ds[h],x);
 }
 int d=hi-lo;
 for(int h=0;h<m;++h)g=gcd(g,ds[h]);
 assert(g&&lo<N);
 int ref=0;while(!ds[ref])++ref;
 bool proportional=true;
 for(int h=0;h<m;++h)for(int j=lo;j<=hi;++j)
  if(V(r.a[h][j])*ds[ref]!=V(r.a[ref][j])*ds[h])proportional=false;
 if(proportional&&lc(r.a[ref]+lo,d)){
  for(int h=0;h<m;++h){fill(r.a[h],r.a[h]+N,0);r.a[h][0]=ds[h]/g;}
  return;
 }
 for(int h=0;h<m;++h){
  for(int j=0;j<=d;++j)r.a[h][j]=r.a[h][j+lo]/g;
  fill(r.a[h]+d+1,r.a[h]+N,0);
 }
 while(d){
  Row q{};bool ok=true;
  for(int h=0;h<m&&ok;++h){
   U prev=0;
   for(int j=0;j<=d;++j){
    if(r.a[h][j]<prev){ok=false;break;}
    q.a[h][j]=prev=r.a[h][j]-prev;
   }
   if(prev)ok=false;
  }
  if(!ok)break;
  r=q;--d;
 }
}
array<Data,2> records(const vector<Geom>&G,int r,int s){
 array<Data,2>D;
 for(auto &e:G){auto &a=e.g;
  int u=min(2,r),v=min(2,s);
  Poly base{{0,1}};
  for(int k=0;k<r-u;++k)base=mul(base,a[1]);
  for(int k=0;k<s-v;++k)base=mul(base,a[3]);
  for(int H=1;H<=2;++H){
   int l=max(0,H-s),m=min(H,r)-l+1;
   unordered_map<K,Row,Hash> tmp;
   for(int t=0;t<m;++t){int h=l+t;
    vector<int> f;
    for(auto [j,c]:array<pair<int,int>,4>{{{0,h},{1,u-h},{2,H-h},{3,v-H+h}}})
     for(int k=0;k<c;++k)f.push_back(j);
    sort(f.begin(),f.end(),[&](int i,int j){return a[i].size()<a[j].size();});
    Poly p=base;for(int j:f)p=mul(p,a[j]);
    for(auto [k,x]:p){
     int z=(U)k&255;assert(z<N);
     tmp[(k-z)/256].a[t][z]=x;
    }
   }
   for(auto &[k,row]:tmp){normalize(row,m);D[H-1][row]+=e.copies;}
  }
 }
 return D;
}
struct Info{
 Row r;U ct;int lo[3],hi[3];U mass=0;int mask=0;
 unsigned pos=0,neg=0;bool wide=false;
};
using Sign=tuple<int,unsigned,unsigned,bool>;
struct Group{vector<int> ids;U ct=0;};
struct Set{
 vector<Info>a;map<Sign,Group> gr;
 map<array<unsigned,3>,U> supports;
};
Set prep(const Data&D,int m,const int*w,bool right){
 Set S;S.a.reserve(D.size());
 for(auto &[row,ct]:D){
  Info f{};f.ct=ct;array<unsigned,3> sp{};
  for(int h=0;h<m;++h){
   auto p=row.a[right?m-1-h:h];
   f.lo[h]=N;f.hi[h]=-1;
   for(int j=0;j<N;++j)if(U x=p[j]){
    f.r.a[h][j]=x*w[h];f.mass+=x*w[h];
    f.lo[h]=min(f.lo[h],j);f.hi[h]=j;
    sp[h]|=1u<<j;f.mask|=1<<h;
   }
  }
  assert(f.mass<(U(1)<<63));
  auto val=[&](int h,int j)->I{return (unsigned)j<N?f.r.a[h][j]:0;};
  for(int h=0;h<m;++h)for(int b=0;b<m;++b)if(sp[h]&&sp[b]){
   for(int k=0;k<=N;++k){
    int lo=max(f.lo[h],f.lo[b]-k),hi=min(f.hi[h]+1,f.hi[b]+1-k);
    for(int t=lo;t<=hi;++t){
     I v=val(h,t)*val(b,t+k-1)-val(h,t-1)*val(b,t+k);
     if(k>=2){if(v<0)f.wide=true;continue;}
     unsigned bit=1u<<((right?h*m+b:b*m+h)+k*m*m);
     if(v<0)f.neg|=bit;else if(v>0)f.pos|=bit;
    }
   }
  }
  auto &g=S.gr[{f.mask,f.pos,f.neg,f.wide}];
  g.ids.push_back(S.a.size());g.ct+=ct;
  S.a.push_back(f);S.supports[sp]+=ct;
 }return S;
}
template<class T,class Twice>bool exact(const Info&l,const Info&r,int m){
 T a[2*N]={};int lo=2*N,hi=-1;
 for(int h=0;h<m;++h)if((l.mask&r.mask)>>h&1){
  int x=l.lo[h],y=l.hi[h],z=r.lo[h],w=r.hi[h];
  lo=min(lo,x+z);hi=max(hi,y+w);
  for(int i=x;i<=y;++i)for(int j=z;j<=w;++j)
   a[i+j]+=T(l.r.a[h][i])*r.r.a[h][j];
 }
 for(int t=lo+1;t<hi;++t)
  if(!a[t] || Twice(a[t])*a[t]<Twice(a[t-1])*a[t+1])return false;
 return true;
}
void check(const Data&D,const Data&E,int r,int s,int H){
 int w[3]={},one[3]={1,1,1},m=0;
 auto C=[](int n,int k){return k==0?1:k==1?n:n*(n-1)/2;};
 for(int h=max(0,H-s);h<=min(r,H);++h)w[m++]=C(r,h)*C(s,H-h);
 auto L=prep(D,m,w,false),R=prep(E,m,one,true);
 for(auto &[x,_]:L.supports)for(auto &[y,__]:R.supports){
  U total=0;
  for(int h=0;h<m;++h)for(U b=x[h];b;b&=b-1)total|=U(y[h])<<__builtin_ctzll(b);
  assert(!(total&(total+(total&-total))));
 }
 U slices=0,mixed=0,pairs=0,big=0;
 for(auto &[u,A]:L.gr)for(auto &[v,B]:R.gr){
  auto [um,up,un,uw]=u;auto [vm,vp,vn,vw]=v;
  if(!(um&vm))continue;
  slices+=A.ct*B.ct;if(__builtin_popcount(um&vm)>1)mixed+=A.ct*B.ct;
  if(!uw&&!vw&&!(un&vp)&&!(up&vn))continue;
  pairs+=U(A.ids.size())*B.ids.size();
  for(int i:A.ids)for(int j:B.ids){
   auto &a=L.a[i],&b=R.a[j];bool ok;
   if(V(a.mass)*b.mass<=UINT64_MAX)ok=exact<U,V>(a,b,m);
   else{++big;ok=exact<V,Big>(a,b,m);}
   if(!ok){
    cout<<"REDUCED FAILURE r,s,H "<<r<<" "<<s<<" "<<H<<"\n";
    for(auto p:{&a,&b})for(int h=0;h<m;++h){
     for(U x:p->r.a[h])cout<<x<<" ";cout<<"\n";
    }cout.flush();exit(2);
   }
  }
 }
 cout<<r<<" "<<s<<" "<<H<<"  "<<slices<<" "<<mixed<<"  "<<D.size()<<" "<<E.size()<<" "<<pairs<<" "<<big<<endl;
}
int main(){
 auto left=read(),right=read();int r,s;
 while(cin>>r>>s){
  auto L=records(left,r,s),R=records(right,s,r);
  for(int H=1;H<=2;++H)check(L[H-1],R[H-1],r,s,H);
 }
}
'''
def config(n):
    from collections import Counter
    g=Counter(geometry(n))
    out=[str(len(g))]
    for quad,copies in g.items():
        out.append(str(copies))
        for arc in quad:
            out.append(str(len(arc))+" "+" ".join(f"{k} {v}" for k,v in arc))
    return "\n".join(out)+"\n"
with TemporaryDirectory() as d:
    exe=Path(d)/"sep"
    subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-o",str(exe)],
                   input=src.encode(),check=True)
    data=config(6)+config(8)
    # First independently reproduce a completed case, then target missing pairs.
    jobs=[(3,2)]+[(s,t) for s in (7,8) for t in range(1,7)]+[(t,8) for t in range(1,8)]+[(7,7),(8,7),(8,8)]
    t=time.monotonic()
    print("r s H  nonzero mixed  left/right reduced signatures fallback pairs 128-bit convolutions",flush=True)
    for r,s in jobs:
        if time.monotonic()-t>235: break
        try:
            q=subprocess.run([exe],input=data+f"{r} {s}\n",text=True,
                             stdout=subprocess.PIPE,timeout=max(1,263-(time.monotonic()-t)))
        except subprocess.TimeoutExpired as e:
            print("unfinished",r,s,e.stdout,flush=True)
            break
        print(q.stdout.rstrip(),"elapsed",round(time.monotonic()-t,1),flush=True)
        if q.returncode: break
```
