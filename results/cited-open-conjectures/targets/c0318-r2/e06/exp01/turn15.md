```python
from math import comb
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time

# Separate ear stars before optimizing: if the whole family has no common
# chord, a high-t subfamily that does have a common chord e must meet a
# witness missing e. This restriction applies even when the witness has low t.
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
static X both(X x,X y){return{x.a&y.a,x.b&y.b};}
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static int pc(X x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
struct V{X x;array<unsigned char,15> h{};int d=0;};
static vector<V> highv,full,Q;
static vector<X> bitv;
static vector<int> ears;
static int H,k;
static auto until=chrono::steady_clock::now();
static long long nodes,packs;
static int flag(const vector<int>& P,X common,int left){
 ++nodes;
 if(chrono::steady_clock::now()>until)return -1;
 if((int)P.size()<=left)return 0;
 if(left<0&&!pc(common))return 1;
 array<int,128> load{};
 for(int i:P)for(int z=0;z<Q[i].d;z++)load[Q[i].h[z]]++;
 int heavy=-1,highest=-1;
 for(int h=0;h<H;h++)if(hit(common,bitv[h])&&load[h]>highest){highest=load[h];heavy=h;}
 if(highest==(int)P.size()&&heavy>=0)return 0;
 // Either the incomplete vertices of a valid packing, or the vertices
 // missing a common chord of the selected prefix, suffice for branching.
 vector<char> pick(P.size(),0);int nbad=0;
 if(left>0){
    ++packs;int L=(left+63)/64;U last=(left&63)?((U(1)<<(left&63))-1):~U(0);
    vector<U> avail(size_t(H)*L,~U(0));vector<X> bins(left);
    for(int h=0;h<H;h++)avail[h*L+L-1]=last;
    for(int j=0;j<(int)P.size();j++){
       const V& v=Q[P[j]];int p=-1;
       for(int u=0;u<L;u++){
          U f=avail[v.h[0]*L+u];
          for(int z=1;z<v.d&&f;z++)f&=avail[v.h[z]*L+u];
          if(f){p=64*u+__builtin_ctzll(f);break;}
       }
       if(p<0){pick[j]=1;nbad++;continue;}
       if(p>=left||hit(bins[p],v.x))abort();bins[p]=un(bins[p],v.x);
       for(int z=0;z<v.d;z++)avail[v.h[z]*L+(p>>6)]&=~(U(1)<<(p&63));
    }
    if(!nbad)return 0;
 }else{fill(pick.begin(),pick.end(),1);nbad=P.size();}
 if(heavy>=0&&(int)P.size()-highest<nbad){
    for(int j=0;j<(int)P.size();j++)pick[j]=!hit(bitv[heavy],Q[P[j]].x);
 }
 for(int j=P.size()-1;j>=0;j--)if(pick[j]){
   int i=P[j];vector<int> next;
   for(int a=0;a<(int)P.size();a++)if(!(a>=j&&pick[a])&&hit(Q[i].x,Q[P[a]].x))next.push_back(P[a]);
   int r=flag(next,both(common,Q[i].x),left-1);if(r)return r;
 }
 return 0;
}
extern "C" int init(int K){
 k=K;X c[17][17]{};H=0;
 for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
   X x;if(H<64)x.a=U(1)<<H;else x.b=U(1)<<(H-64);
   c[i][j]=x;bitv.push_back(x);if(j==i+2)ears.push_back(H);H++;
 }
 vector<X> g[17][17];
 for(int d=1;d<=k;d++)for(int i=0;i+d<=k;i++){
   int j=i+d;if(d==1){g[i][j].push_back({});continue;}
   for(int s=i+1;s<j;s++){
     X add=un(c[i][s],c[s][j]);
     for(X x:g[i][s])for(X y:g[s][j])g[i][j].push_back(un(add,un(x,y)));
   }
 }
 auto build=[](X x){
   V v;v.x=x;for(int z=0;z<2;z++)for(U s=z?x.b:x.a;s;s&=s-1)v.h[v.d++]=64*z+__builtin_ctzll(s);
   return v;
 };
 for(X x:g[0][k])if(pc(x)>=2&&k-1-pc(x)>=7)highv.push_back(build(x));
 for(X x:g[0][k-1])full.push_back(build(un(x,c[0][k-1])));
 if(full.size()!=742900)abort();
 return g[0][k].size();
}
extern "C" int commonbound(int q,int* res){
 Q.clear();for(const V& v:highv)if(k-1-v.d>=q)Q.push_back(v);
 vector<char> ise(H);for(int e:ears)ise[e]=1;
 vector<int> cnt(H);
 for(const V& v:Q)for(int z=0;z<v.d;z++)cnt[v.h[z]]++;
 int best=0;
 for(int h=0;h<H;h++)if(!ise[h])best=max(best,cnt[h]);
 res[0]=best;res[1]=0;
 for(int id=0;id<((int)ears.size()+1)/2;id++){
   int e=ears[id];vector<X> star;
   for(const V& v:Q)if(hit(v.x,bitv[e]))star.push_back(v.x);
   int L=(star.size()+63)/64;if(!L)continue;
   vector<U> inc(size_t(H)*L);
   for(int j=0;j<(int)star.size();j++)for(int h=0;h<H;h++)if(hit(star[j],bitv[h]))
       inc[h*L+(j>>6)]|=U(1)<<(j&63);
   int m=0;vector<U> coverage(L);
   // Any trace missing this ear extends to a triangulation of the
   // k-gon still missing it: in a completion flip the ear if necessary.
   for(const V& x:full)if(!hit(x.x,bitv[e])){
      fill(coverage.begin(),coverage.end(),0);
      for(int z=0;z<x.d;z++){
        const U* b=&inc[x.h[z]*L];for(int j=0;j<L;j++)coverage[j]|=b[j];
      }
      int a=0;for(U b:coverage)a+=__builtin_popcountll(b);m=max(m,a);
   }
   res[2+id]=m;res[1]=max(res[1],m);best=max(best,m);
 }
 return best;
}
extern "C" int decide(int cap,double sec,long long* st){
 array<int,128> load{};for(const V& v:Q)for(int j=0;j<v.d;j++)load[v.h[j]]++;
 vector<int>P(Q.size());iota(P.begin(),P.end(),0);vector<long long>d(Q.size());
 for(int i:P)for(int z=0;z<Q[i].d;z++)d[i]+=1LL*load[Q[i].h[z]]*load[Q[i].h[z]];
 sort(P.begin(),P.end(),[&](int i,int j){return d[i]!=d[j]?d[i]>d[j]:i<j;});
 nodes=packs=0;until=chrono::steady_clock::now()+chrono::milliseconds((int)(sec*1000));
 int r=flag(P,{~U(0),~U(0)},cap);st[0]=nodes;st[1]=packs;st[2]=Q.size();return r;
}
'''
k=15
def C(i):return comb(2*i,i)//(i+1)
def W(m,t):return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)
S=[0,208012,208012,149226,90440,48450,23256,9996,3808,1260,350,77,12,1]
base=[0,788320,567839,347180,184589,87210,38760,15504,5508,1700,440,90,13,1]
ub=base[:]
def wtbound(w):
    return sum((w[t]-w[t-1])*ub[t] for t in range(1,14))
def polynomial(t,m0):
    p=[t+1]
    for s in range(1,k-2):
        a,b=(2*m0+s-1,2) if s<t else (m0+s+1,1)
        p=[a*v+b*u for v,u in zip(p+[0],[0]+p)]
    return p
def gapcoef(m0):
    pp=[[0]*(k-2)]+[polynomial(t,m0) for t in range(1,14)]
    return [sum(S[t]*pp[t][j]-(pp[t][j]-pp[t-1][j])*ub[t] for t in range(1,14))
            for j in range(k-2)]

end=time.monotonic()+266
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"short.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so);assert lib.init(k)==2674440
    data=(ct.c_int*12)();stats=(ct.c_longlong*3)()
    for q in (13,12,11,10,9,8,7):
        if time.monotonic()>end-20:break
        s=time.monotonic();b=lib.commonbound(q,data)
        print("q",q,"common-chord high bounds: nonear",data[0],"ears",list(data)[2:9],
              "max",b,"seconds",round(time.monotonic()-s,3),flush=True)
        for target in dict.fromkeys([b,(b+2*base[q])//3]):
            sec=min(end-time.monotonic()-2,45 if q>=9 else 32)
            if sec<1:break
            s=time.monotonic();r=lib.decide(target,ct.c_double(sec),stats)
            print("q",q,"empty-common high decision >",target,{-1:"TIMEOUT",0:"EXCLUDED",1:"PRESENT"}[r],
                  "nodes/packs/high pool",list(stats),"seconds",round(time.monotonic()-s,3),flush=True)
            if r==0:
                ub[q]=min(ub[q],target);break
        w=[0]+[(t+1)*2**t for t in range(1,14)]
        print("limit upper for whole family with no common chord",wtbound(w),"ear",4**13,flush=True)
    print("CERTIFIED nontrivial unit-tail upper bounds",ub[1:],flush=True)
    # A family with any common chord is bounded by the largest single
    # chord star, an ear. Verify finite and limiting conclusions separately.
    for m in (1,2,3,4,5,8,12,20,50,100):
        upper=wtbound([0]+[W(m,t) for t in range(1,14)])
        print("n",k+m,"nontrivial upper",upper,"ear",C(k+m-3),flush=True)
    if wtbound([0]+[(t+1)*2**t for t in range(1,14)])<4**13:
        hi=1
        while min(gapcoef(hi))<0:hi*=2
        l=0
        while hi-l>1:
            m=(hi+l)//2
            if min(gapcoef(m))>=0:hi=m
            else:l=m
        print("EXACT k15 limit",4**13,"and all finite n >=",k+hi,
              "positive-scaled star-minus-upper polynomial at m0",hi,gapcoef(hi),flush=True)
```
