```python
from math import comb
from pathlib import Path
import ctypes as ct
import tempfile, shutil, subprocess, time

# A clique of more than B traces survives (B+1)-core pruning when
# neighborhoods include the trace itself. This also prunes witnesses
# outside a hot star before recursing on their meeting pools.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;using S=vector<U>;
struct X{U a=0,b=0;};
static X un(X x,X y){return{x.a|y.a,x.b|y.b};}
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static int pc(X x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
struct V{X x;int d=0,h[10]{},ears=0;};
static vector<V> v;
static vector<S> inc,adj;
static int H,L,N,B,rootleft;
static long long calls,cuts,colors,groups,miss;
static auto endt=chrono::steady_clock::now();
static int sz(const S& p){int n=0;for(U u:p)n+=__builtin_popcountll(u);return n;}
static int countmeet(const S& p,const S& q){
 int n=0;for(int j=0;j<L;j++)n+=__builtin_popcountll(p[j]&q[j]);return n;
}
static void drop(S& p,int i){p[i>>6]&=~(U(1)<<(i&63));}
static bool has(const S& p,int i){return (p[i>>6]>>(i&63))&1;}
static vector<int> ids(const S& p){
 vector<int> r;for(int j=0;j<L;j++)for(U s=p[j];s;s&=s-1)r.push_back(64*j+__builtin_ctzll(s));
 return r;
}
static int trim(S& p,int n){
 for(int pass=0;pass<5&&n>B;pass++){
    int before=n;
    for(int j=0;j<L&&n>B;j++)for(U s=p[j];s&&n>B;s&=s-1){
       int i=64*j+__builtin_ctzll(s);
       if(countmeet(p,adj[i])<=B){drop(p,i);--n;++cuts;}
    }
    if(before-n<=max(2,n/100))break;
 }
 return n;
}
static bool packing(const S& p,const array<int,128>& load){
 ++colors;
 struct Key{int hot;long long sq;int id;};
 vector<Key> K;
 for(int i:ids(p)){
   int hot=0;long long sq=0;
   for(int z=0;z<v[i].d;z++){int a=load[v[i].h[z]];hot+=(100*a>=92*B);sq+=1LL*a*a;}
   K.push_back({hot,sq,i});
 }
 sort(K.begin(),K.end(),[](auto x,auto y){
   if(x.hot!=y.hot)return x.hot>y.hot;if(x.sq!=y.sq)return x.sq>y.sq;return x.id<y.id;
 });
 int w=(B+63)/64;vector<U> f(size_t(w)*H,~U(0));vector<X> bins(B);
 if(B&63)for(int h=0;h<H;h++)f[h*w+w-1]=(U(1)<<(B&63))-1;
 for(auto key:K){
    const V& x=v[key.id];int b=-1;
    for(int j=0;j<w;j++){
       U free=f[x.h[0]*w+j];
       for(int z=1;z<x.d&&free;z++)free&=f[x.h[z]*w+j];
       if(free){b=64*j+__builtin_ctzll(free);break;}
    }
    if(b<0)return false;
    if(b>=B||hit(bins[b],x.x))abort();bins[b]=un(bins[b],x.x);
    for(int z=0;z<x.d;z++)f[x.h[z]*w+(b>>6)]&=~(U(1)<<(b&63));
 }
 return true;
}
static S pool(const S& p,const vector<int>& a,int l,int r){
 S out(L);
 for(int z=l;z<r;z++){
   const S& hood=adj[a[z]];for(int j=0;j<L;j++)out[j]|=hood[j];
 }
 for(int j=0;j<L;j++)out[j]&=p[j];return out;
}
// p always contains the entire putative high-tail clique, not merely
// candidates to add to a prefix. A common chord of p therefore suffices.
static bool solve(S p,int depth,X used,bool root){
 ++calls;int n=sz(p);if(n<=B)return true;
 if(chrono::steady_clock::now()>=endt)return false;
 n=trim(p,n);if(root)rootleft=n;if(n<=B)return true;
 array<int,128> load{};int mx=0,h=-1;
 for(int z=0;z<H;z++){
    int d=load[z]=countmeet(p,inc[z]);if(d==n)return true;mx=max(mx,d);
    bool old=(z<64?(used.a>>z):(used.b>>(z-64)))&1;
    if(!old&&(h<0||d>load[h]))h=z;
 }
 if(mx<=B&&packing(p,load))return true;
 if(!depth||h<0)return false;
 if(h<64)used.a|=U(1)<<h;else used.b|=U(1)<<(h-64);
 // Exhaust all possible witnesses against h. Even at root there is
 // no need to process a single member of the h-star itself.
 vector<int> a;
 for(int j=0;j<L;j++)for(U s=p[j]&~inc[h][j];s;s&=s-1)a.push_back(64*j+__builtin_ctzll(s));
 sort(a.begin(),a.end(),[](int i,int j){
   int u=__builtin_popcount(v[i].ears),w=__builtin_popcount(v[j].ears);
   if(u!=w)return u<w;if(v[i].ears!=v[j].ears)return v[i].ears<v[j].ears;
   if(v[i].d!=v[j].d)return v[i].d<v[j].d;return i<j;
 });
 int fails=0;
 auto batch=[&](auto&& self,int l,int r)->bool{
    if(chrono::steady_clock::now()>=endt)return false;
    S q=pool(p,a,l,r);int m=sz(q);
    bool ok=(m<=B);
    if(!ok&&m<n){
       if(r-l==1)ok=solve(move(q),depth-1,used,false);
       else {
          // A whole group often has small core even if its raw pool is large.
          ok=solve(move(q),0,used,false);
       }
    }
    if(!ok&&r-l>1){
       int z=(r+l)/2;
       if(!self(self,l,z)&&!root)return false;
       return self(self,z,r);
    }
    if(!ok){fails++;return false;}
    for(int z=l;z<r;z++)if(has(p,a[z])){drop(p,a[z]);n--;}
    groups++;return true;
 };
 for(int l=0;l<(int)a.size();){
   if(chrono::steady_clock::now()>=endt){if(root)rootleft=n;return false;}
   int r=l+1;
   while(r<(int)a.size()&&r-l<(root?32:12)&&v[a[r]].ears==v[a[l]].ears)r++;
   if(!batch(batch,l,r)&&!root)return false;l=r;
   if(n<=B){if(root)rootleft=n;return true;}
 }
 if(root)rootleft=n;
 if(!fails)return true;
 if(!root)return false;
 n=trim(p,n);rootleft=n;if(n<=B)return true;
 for(int z=0;z<H;z++){load[z]=countmeet(p,inc[z]);if(load[z]==n)return true;}
 if(*max_element(load.begin(),load.begin()+H)<=B&&packing(p,load))return true;
 // Fresh choice of witness chord on the strictly smaller residual.
 if(n<N&&depth>1)return solve(move(p),depth-1,{},false);
 miss+=fails;return false;
}
extern "C" int init(int k,int q){
 H=0;v.clear();X c[17][17]{};int ear[128]{};
 for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
    X x;if(H<64)x.a=U(1)<<H;else x.b=U(1)<<(H-64);
    c[i][j]=x;if(j==i+2)ear[H]=1<<i;H++;
 }
 vector<X> g[17][17];int md=k-1-q;
 for(int d=1;d<=k;d++)for(int i=0;i+d<=k;i++){
    int j=i+d;if(d==1){g[i][j].push_back({});continue;}
    for(int s=i+1;s<j;s++){
       X add=un(c[i][s],c[s][j]);
       for(X x:g[i][s])for(X y:g[s][j]){
          X z=un(add,un(x,y));if(pc(z)<=md)g[i][j].push_back(z);
       }
    }
 }
 for(X x:g[0][k])if(pc(x)>=2){
    V y;y.x=x;for(int b=0;b<2;b++)for(U u=b?x.b:x.a;u;u&=u-1){
       int h=64*b+__builtin_ctzll(u);y.h[y.d++]=h;y.ears|=ear[h];
    }
    v.push_back(y);
 }
 N=v.size();L=(N+63)/64;inc.assign(H,S(L));adj.assign(N,S(L));
 for(int i=0;i<N;i++)for(int z=0;z<v[i].d;z++)inc[v[i].h[z]][i>>6]|=U(1)<<(i&63);
 for(int i=0;i<N;i++)for(int z=0;z<v[i].d;z++)
    for(int j=0;j<L;j++)adj[i][j]|=inc[v[i].h[z]][j];
 return N;
}
extern "C" int run(int cap,int depth,double sec,long long* st){
 B=cap;calls=cuts=colors=groups=miss=0;rootleft=N;
 endt=chrono::steady_clock::now()+chrono::milliseconds((int)(sec*1000));
 S p(L,~U(0));if(N&63)p[L-1]=(U(1)<<(N&63))-1;
 bool ok=solve(move(p),depth,{},true);
 st[0]=calls;st[1]=cuts;st[2]=colors;st[3]=groups;st[4]=rootleft;return ok;
}
'''
S=[0,208012,208012,149226,90440,48450,23256,9996,3808,1260,350,77,12,1]
ub=[0,788320,567839,347180,184589,87210,38760,15504,5508,1700,327,58,6,0]
def W(m,t):return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)
def upper(w):return sum((w[t]-w[t-1])*ub[t] for t in range(1,14))
def poly(t,m):
    p=[t+1]
    for s in range(1,13):
        a,b=(2*m+s-1,2) if s<t else (m+s+1,1)
        p=[a*v+b*u for v,u in zip(p+[0],[0]+p)]
    return p
def gap(m):
    p=[[0]*13]+[poly(t,m) for t in range(1,14)]
    return [sum(S[t]*p[t][j]-(p[t][j]-p[t-1][j])*ub[t] for t in range(1,14)) for j in range(13)]

end=time.monotonic()+269
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"core.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so);st=(ct.c_longlong*5)()
    for q,n,targets in [(9,7738,[1588,1476,1364]),(8,23242,[5210,5062,4616])]:
        if time.monotonic()>end-3:break
        assert lib.init(15,q)==n
        for target in targets:
            sec=min(end-time.monotonic()-1,36 if q==9 else 62)
            if sec<1:break
            s=time.monotonic();ok=lib.run(target,5,ct.c_double(sec),st)
            print("q",q,"cap",target,"CERTIFIED" if ok else "NOT CERTIFIED",
                  "pools/core-deletions/colorings/peels/residual",list(st),
                  "seconds",round(time.monotonic()-s,3),flush=True)
            if ok:ub[q]=target
    hi=1
    while min(gap(hi))<0:hi*=2
    l=0
    while hi-l>1:
        m=(hi+l)//2
        if min(gap(m))>=0:hi=m
        else:l=m
    print("k15 nontrivial caps",ub[1:],"limit upper",upper([0]+[(t+1)*2**t for t in range(1,14)]),
          "ear",4**13,"all finite n >=",15+hi,"certified",flush=True)
    print("scaled coefficients",gap(hi),flush=True)
```
