```python
from math import comb
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time

# Decide whether a high-t clique with EMPTY total intersection exceeds cap.
# If a chord shared by the prefix is overloaded, force a witness missing
# it immediately, even when a greedy coloring has fewer unplaced vertices.
# Branching on unplaced members of the overloaded star instead repeatedly
# rediscovers the same trivial clique.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std; using U=uint64_t;
struct X{U a=0,b=0;};
static X un(X x,X y){return{x.a|y.a,x.b|y.b};}
static X inter(X x,X y){return{x.a&y.a,x.b&y.b};}
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static int pc(X x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
struct V{X x;int d=0,h[10]{};};
static vector<V> v;
static vector<X> chord;
static vector<vector<U>> adj,inc;
static int H,L,N,cap,margin,processed;
static long long nodes,packcalls,forced;
static auto deadline=chrono::steady_clock::now();
using Set=vector<U>;
static int size(const Set& s){int n=0;for(U u:s)n+=__builtin_popcountll(u);return n;}
static void drop(Set& s,int i){s[i>>6]&=~(U(1)<<(i&63));}
static bool has(const Set& s,int i){return (s[i>>6]>>(i&63))&1;}
static Set meet(const Set& x,const Set& y){Set r(L);for(int j=0;j<L;j++)r[j]=x[j]&y[j];return r;}
static int isize(const Set& x,const Set& y){
 int n=0;for(int j=0;j<L;j++)n+=__builtin_popcountll(x[j]&y[j]);return n;
}
static void items(const Set& p,vector<int>& I){
 for(int j=0;j<L;j++)for(U s=p[j];s;s&=s-1)I.push_back(64*j+__builtin_ctzll(s));
}
// Assign actual traces to cap bins; independently check a bin's chord union
// on every placement. Unplaced traces form a valid hitting list for excess.
static void pack(const Set& P,int left,vector<int>& bad){
 ++packcalls;vector<int> I;items(P,I);
 if(left<=0){bad.swap(I);return;}
 int l=(left+63)/64;U lm=(left&63)?((U(1)<<(left&63))-1):~U(0);
 vector<U> avail(size_t(H)*l,~U(0));vector<X> bins(left);
 for(int h=0;h<H;h++)avail[h*l+l-1]=lm;
 for(int i:I){
   const V& x=v[i];int p=-1;
   for(int j=0;j<l;j++){
     U s=avail[x.h[0]*l+j];
     for(int z=1;z<x.d&&s;z++)s&=avail[x.h[z]*l+j];
     if(s){p=64*j+__builtin_ctzll(s);break;}
   }
   if(p<0){bad.push_back(i);continue;}
   if(p>=left||hit(bins[p],x.x))abort();
   bins[p]=un(bins[p],x.x);
   for(int z=0;z<x.d;z++)avail[x.h[z]*l+(p>>6)]&=~(U(1)<<(p&63));
 }
}
static int dfs(Set P,X common,int left){
 ++nodes;if((nodes&255)==1&&chrono::steady_clock::now()>=deadline)return -1;
 if(left<0&&!pc(common))return 1;
 int n=size(P);if(n<=left||!n)return 0;
 int heavy=-1,load=-1;
 for(int b=0;b<2;b++)for(U s=b?common.b:common.a;s;s&=s-1){
   int h=64*b+__builtin_ctzll(s),d=isize(P,inc[h]);
   if(d==n)return 0;
   if(d>load){load=d;heavy=h;}
 }
 vector<int> branch;
 if(heavy>=0&&load>=max(1,left-margin)){
   ++forced;
   for(int j=0;j<L;j++)for(U s=P[j]&~inc[heavy][j];s;s&=s-1)
     branch.push_back(64*j+__builtin_ctzll(s));
 }else{
   pack(P,left,branch);if(branch.empty())return 0;
   if(heavy>=0&&n-load<(int)branch.size()){
      ++forced;branch.clear();
      for(int j=0;j<L;j++)for(U s=P[j]&~inc[heavy][j];s;s&=s-1)
        branch.push_back(64*j+__builtin_ctzll(s));
   }
 }
 // Small traces cut neighborhoods more, so test them first and discard
 // each before building the subsequent residuals.
 sort(branch.begin(),branch.end(),[](int i,int j){
   return v[i].d!=v[j].d?v[i].d<v[j].d:i>j;
 });
 for(int i:branch){
   drop(P,i);int r=dfs(meet(P,adj[i]),inter(common,v[i].x),left-1);if(r)return r;
 }
 return 0;
}
extern "C" int init(int k,int q){
 H=0;chord.clear();v.clear();X c[17][17]{};
 for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
    X x;if(H<64)x.a=U(1)<<H;else x.b=U(1)<<(H-64);
    c[i][j]=x;chord.push_back(x);H++;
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
 array<int,128> load{};
 for(X x:g[0][k])if(pc(x)>=2){
    V y;y.x=x;for(int p=0;p<2;p++)for(U s=p?x.b:x.a;s;s&=s-1){
       int h=64*p+__builtin_ctzll(s);y.h[y.d++]=h;load[h]++;
    }
    v.push_back(y);
 }
 auto score=[&](const V& x){long long d=0;for(int z=0;z<x.d;z++)d+=1LL*load[x.h[z]]*load[x.h[z]];return d;};
 sort(v.begin(),v.end(),[&](const V& x,const V& y){
    if(x.d!=y.d)return x.d>y.d;
    auto a=score(x),b=score(y);if(a!=b)return a>b;
    return x.x.b!=y.x.b?x.x.b<y.x.b:x.x.a<y.x.a;
 });
 N=v.size();L=(N+63)/64;inc.assign(H,Set(L));adj.assign(N,Set(L));
 for(int i=0;i<N;i++)for(int z=0;z<v[i].d;z++)inc[v[i].h[z]][i>>6]|=U(1)<<(i&63);
 for(int i=0;i<N;i++)for(int z=0;z<v[i].d;z++)for(int j=0;j<L;j++)adj[i][j]|=inc[v[i].h[z]][j];
 return N;
}
extern "C" int solve(int bound,int slack,double sec,long long* st){
 cap=bound;margin=slack;nodes=packcalls=forced=processed=0;
 deadline=chrono::steady_clock::now()+chrono::milliseconds((int)(sec*1000));
 Set P(L,~U(0));if(N&63)P[L-1]=(U(1)<<(N&63))-1;
 int r=0;
 // An excess not contained in a star must contain an unplaced root trace.
 vector<int> piv;pack(P,cap,piv);
 sort(piv.begin(),piv.end(),[](int a,int b){return v[a].d!=v[b].d?v[a].d<v[b].d:a>b;});
 for(int i:piv){
   if(chrono::steady_clock::now()>deadline){r=-1;break;}
   drop(P,i);r=dfs(meet(P,adj[i]),v[i].x,cap-1);if(r)break;processed++;
 }
 st[0]=piv.size();st[1]=processed;st[2]=nodes;st[3]=forced;st[4]=packcalls;return r;
}
'''
S=[0,208012,208012,149226,90440,48450,23256,9996,3808,1260,350,77,12,1]
ub=[0,788320,567839,347180,184589,87210,38760,15504,5508,1700,440,58,6,0]
def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)
def upper(w):
    return sum((w[t]-w[t-1])*ub[t] for t in range(1,14))
def poly(t,m):
    p=[t+1]
    for s in range(1,13):
        a,b=(2*m+s-1,2) if s<t else (m+s+1,1)
        p=[a*v+b*u for v,u in zip(p+[0],[0]+p)]
    return p
def gap(m):
    p=[[0]*13]+[poly(t,m) for t in range(1,14)]
    return [sum(S[t]*p[t][j]-(p[t][j]-p[t-1][j])*ub[t] for t in range(1,14)) for j in range(13)]

end=time.monotonic()+267
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"force.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so);st=(ct.c_longlong*5)()
    # These are upper bounds for the common-chord high subfamilies
    # of a whole family lacking a common chord, from turn 15.
    for q,b,n in [(10,327,2230),(9,1364,7738),(8,4616,23242)]:
        if time.monotonic()>end-4:break
        assert lib.init(15,q)==n
        for target in dict.fromkeys([b,(2*b+ub[q])//3,(b+2*ub[q])//3]):
            sec=min(end-time.monotonic()-1,{10:23,9:42,8:54}[q])
            if sec<1:break
            s=time.monotonic()
            r=lib.solve(target,max(3,target//30),ct.c_double(sec),st)
            print("q",q,"cap",target,"empty-common decision",
                  {-1:"TIMEOUT",0:"EXCLUDED",1:"PRESENT"}[r],
                  "root pivots/done/nodes/forced/packs",list(st),"seconds",round(time.monotonic()-s,3),flush=True)
            if r==0:
                ub[q]=target;break
    print("nontrivial tail caps",ub[1:],flush=True)
    lim=upper([0]+[(t+1)*2**t for t in range(1,14)])
    print("k15 limit nontrivial upper",lim,"ear",4**13,flush=True)
    if lim<4**13:
        hi=1
        while min(gap(hi))<0:hi*=2
        l=0
        while hi-l>1:
            m=(hi+l)//2
            if min(gap(m))>=0:hi=m
            else:l=m
        for m in {1,max(1,hi-1),hi}:
            up=upper([0]+[W(m,t) for t in range(1,14)])
            ear=comb(2*(m+12),m+12)//(m+13)
            print("n",15+m,"nontrivial upper",up,"ear",ear,flush=True)
        print("EXACT k15 limit",4**13,"and every n >=",15+hi,
              "star-minus-upper scaled coefficients at m0",hi,gap(hi),flush=True)
```
