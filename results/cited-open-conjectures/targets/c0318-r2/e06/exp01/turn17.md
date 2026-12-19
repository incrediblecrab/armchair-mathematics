```python
from math import comb
from pathlib import Path
import ctypes as ct
import tempfile, shutil, subprocess, time

# Test high tails by certified removal, not by branching down to a clique.
# In a high subfamily with empty common intersection there must be a
# witness missing any chosen hot chord.  A group of such witnesses can
# be removed after bounding its entire union-of-neighborhoods pool.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;
struct X{U a=0,b=0;};
static X un(X x,X y){return{x.a|y.a,x.b|y.b};}
static bool hit(X x,X y){return(x.a&y.a)||(x.b&y.b);}
static int pc(X x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct V{X x;int d=0,h[12]{},e=0;U key;};
using S=vector<U>;
static vector<V> v;
static vector<S> inc;
static vector<int> ordering;
static int H,N,L,B,rootleft,blocksz;
static long long calls,packed,counts,pruned,depthhits;
static auto until=chrono::steady_clock::now();
static int sz(const S& p){int n=0;for(U u:p)n+=__builtin_popcountll(u);return n;}
static void drop(S& p,int i){p[i>>6]&=~(U(1)<<(i&63));}
static bool has(const S& p,int i){return (p[i>>6]>>(i&63))&1;}
static vector<int> ids(const S& p){
 vector<int> a;
 for(int j=0;j<L;j++)for(U s=p[j];s;s&=s-1)a.push_back(64*j+__builtin_ctzll(s));
 return a;
}
static S restrictto(const S& p,X k){
 S out(L);
 for(int b=0;b<2;b++)for(U u=b?k.b:k.a;u;u&=u-1){
   const S& a=inc[64*b+__builtin_ctzll(u)];
   for(int j=0;j<L;j++)out[j]|=a[j];
 }
 for(int j=0;j<L;j++)out[j]&=p[j];
 return out;
}
static int load(const S& p,int h){
 int n=0;for(int j=0;j<L;j++)n+=__builtin_popcountll(p[j]&inc[h][j]);return n;
}
static bool color(const S& p,const array<int,128>& loads){
 ++packed;vector<int>a=ids(p);
 struct Key{int hot;long long sq;int id;};
 vector<Key> keys;keys.reserve(a.size());
 for(int i:a){
    const V& x=v[i];int hot=0;long long sq=0;
    for(int z=0;z<x.d;z++){int d=loads[x.h[z]];hot+=(100*d>=90*B);sq+=1LL*d*d;}
    keys.push_back({hot,sq,i});
 }
 sort(keys.begin(),keys.end(),[](auto& x,auto& y){
    if(x.hot!=y.hot)return x.hot>y.hot;
    if(x.sq!=y.sq)return x.sq>y.sq;return x.id<y.id;
 });
 int w=(B+63)/64;U last=(B&63)?((U(1)<<(B&63))-1):~U(0);
 S avail(size_t(H)*w,~U(0));vector<X> bins(B);
 for(int h=0;h<H;h++)avail[h*w+w-1]=last;
 for(Key k:keys){
    const V& x=v[k.id];int b=-1;
    for(int j=0;j<w;j++){
       U f=avail[x.h[0]*w+j];
       for(int z=1;z<x.d&&f;z++)f&=avail[x.h[z]*w+j];
       if(f){b=64*j+__builtin_ctzll(f);break;}
    }
    if(b<0)return false;
    if(b>=B||hit(bins[b],x.x))abort();bins[b]=un(bins[b],x.x);
    for(int z=0;z<x.d;z++)avail[x.h[z]*w+(b>>6)]&=~(U(1)<<(b&63));
 }
 return true;
}
static bool certify(S p,X tried,int depth,bool root){
 ++calls;int n=sz(p);
 if(n<=B){counts++;return true;}
 if(chrono::steady_clock::now()>=until)return false;
 array<int,128> loads{};int h=-1,mx=0;
 for(int j=0;j<H;j++){
   int c=loads[j]=load(p,j);
   if(c==n){counts++;return true;} // every high trace in this pool shares j
   mx=max(mx,c);
   bool old=(j<64?(tried.a>>j):(tried.b>>(j-64)))&1;
   if(!old&&(h<0||c>loads[h]))h=j;
 }
 if(mx<=B&&color(p,loads))return true;
 if(depth==0||h<0){depthhits++;return false;}
 if(h<64)tried.a|=U(1)<<h;else tried.b|=U(1)<<(h-64);
 vector<int> a;
 // At root peel ear-poor anchors even if they contain h. At a lower
 // node only traces outside h need be handled.
 for(int i:ordering)if(has(p,i)&&(root||!has(inc[h],i)))a.push_back(i);
 int fails=0;
 auto batch=[&](auto&& self,int l,int r)->bool{
    X K{};for(int j=l;j<r;j++)K=un(K,v[a[j]].x);
    S pool=restrictto(p,K);int small=sz(pool);
    bool ok=small<=B;
    if(ok)counts++;
    if(!ok&&small<n){
       // Spend the next witness recursion on a precise anchor.
       ok=certify(move(pool),tried,(r-l==1)?depth-1:0,false);
    }
    if(!ok&&chrono::steady_clock::now()>=until)return false;
    if(!ok&&r-l>1){
       int m=(r+l)/2;
       bool ldone=self(self,l,m);
       if(!ldone&&!root)return false;
       bool rdone=self(self,m,r);
       return ldone&&rdone;
    }
    if(!ok){fails++;return false;}
    for(int j=l;j<r;j++)drop(p,a[j]);
    pruned+=r-l;return true;
 };
 for(int l=0;l<(int)a.size();){
    if(chrono::steady_clock::now()>=until){if(root)rootleft=sz(p);return false;}
    int r=l+1;
    while(r<(int)a.size()&&r-l<blocksz&&v[a[r]].e==v[a[l]].e)r++;
    if(!batch(batch,l,r)&&!root)return false;l=r;
    if(root&&sz(p)<=B){rootleft=sz(p);return true;}
 }
 if(root)rootleft=sz(p);
 if(!fails)return true;
 if(root){
   for(int j=0;j<H;j++){loads[j]=load(p,j);if(loads[j]>B)return false;}
   return color(p,loads);
 }
 return false;
}
extern "C" int init(int k,int q){
 H=0;v.clear();X c[17][17]{};int ear[128]{};
 for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
   X x;if(H<64)x.a=U(1)<<H;else x.b=U(1)<<(H-64);
   c[i][j]=x;if(j==i+2)ear[H]=1<<i;H++;
 }
 vector<X> g[17][17];int maxd=k-1-q;
 for(int d=1;d<=k;d++)for(int i=0;i+d<=k;i++){
   int j=i+d;if(d==1){g[i][j].push_back({});continue;}
   for(int s=i+1;s<j;s++){
     X add=un(c[i][s],c[s][j]);
     for(X x:g[i][s])for(X y:g[s][j]){
        X z=un(add,un(x,y));if(pc(z)<=maxd)g[i][j].push_back(z);
     }
   }
 }
 for(X x:g[0][k])if(pc(x)>=2){
    V y;y.x=x;y.key=mix(x.a^mix(x.b));
    for(int p=0;p<2;p++)for(U s=p?x.b:x.a;s;s&=s-1){
       int h=64*p+__builtin_ctzll(s);y.h[y.d++]=h;y.e|=ear[h];
    }
    v.push_back(y);
 }
 N=v.size();L=(N+63)/64;inc.assign(H,S(L));ordering.resize(N);
 iota(ordering.begin(),ordering.end(),0);
 for(int i=0;i<N;i++)for(int j=0;j<v[i].d;j++)inc[v[i].h[j]][i>>6]|=U(1)<<(i&63);
 sort(ordering.begin(),ordering.end(),[](int i,int j){
   const V& x=v[i],&y=v[j];int a=__builtin_popcount(x.e),b=__builtin_popcount(y.e);
   if(a!=b)return a<b;if(x.e!=y.e)return x.e<y.e;
   if(x.d!=y.d)return x.d<y.d;
   if(x.x.b!=y.x.b)return x.x.b<y.x.b;return x.x.a<y.x.a;
 });
 return N;
}
extern "C" int run(int cap,int d,int bs,double sec,long long* st){
 B=cap;blocksz=bs;calls=packed=counts=pruned=depthhits=0;rootleft=N;
 until=chrono::steady_clock::now()+chrono::milliseconds((int)(sec*1000));
 S p(L,~U(0));if(N&63)p[L-1]=(U(1)<<(N&63))-1;
 bool r=certify(move(p),{},d,true);
 st[0]=calls;st[1]=packed;st[2]=counts;st[3]=pruned;st[4]=depthhits;st[5]=rootleft;
 return r;
}
'''
S=[0,208012,208012,149226,90440,48450,23256,9996,3808,1260,350,77,12,1]
ub=[0,788320,567839,347180,184589,87210,38760,15504,5508,1700,327,58,6,0]
def W(m,t):return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)
def upper(w):return sum((w[t]-w[t-1])*ub[t] for t in range(1,14))
def polynomial(t,m):
    p=[t+1]
    for s in range(1,13):
        a,b=(2*m+s-1,2) if s<t else (m+s+1,1)
        p=[a*v+b*u for v,u in zip(p+[0],[0]+p)]
    return p
def gap(m):
    p=[[0]*13]+[polynomial(t,m) for t in range(1,14)]
    return [sum(S[t]*p[t][j]-(p[t][j]-p[t-1][j])*ub[t] for t in range(1,14)) for j in range(13)]

end=time.monotonic()+267
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"nested.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so);st=(ct.c_longlong*6)()
    for q,b,n in [(9,1364,7738),(8,4616,23242)]:
        assert lib.init(15,q)==n
        for target in dict.fromkeys([(b+ub[q])//2,b,(b+2*ub[q])//3]):
            if target>=ub[q]:continue
            sec=min(end-time.monotonic()-1,42 if q==9 else 52)
            if sec<1:break
            start=time.monotonic();ok=lib.run(target,4,16,ct.c_double(sec),st)
            print("q",q,"empty-common cap",target,"CERTIFIED" if ok else "NOT CERTIFIED",
                  "calls/colors/trivial/pruned/depth-stops/root-residual",list(st),
                  "seconds",round(time.monotonic()-start,3),flush=True)
            if ok:ub[q]=target
    lim=upper([0]+[(t+1)*2**t for t in range(1,14)])
    hi=1
    while min(gap(hi))<0:hi*=2
    l=0
    while hi-l>1:
        m=(l+hi)//2
        if min(gap(m))>=0:hi=m
        else:l=m
    print("nontrivial tail caps",ub[1:],"limit upper",lim,"ear",4**13,
          "all finite n >=",15+hi,"certified",flush=True)
    print("scaled coefficients",gap(hi),flush=True)
```
