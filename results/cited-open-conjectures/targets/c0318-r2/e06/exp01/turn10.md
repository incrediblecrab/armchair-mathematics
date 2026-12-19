```python
from functools import cache
from collections import Counter
from math import comb, prod
import ctypes as ct
from pathlib import Path
import tempfile, subprocess, shutil, time

k=14
ch=[(i,j) for i in range(k) for j in range(i+2,k)]
cb={e:1<<h for h,e in enumerate(ch)}
@cache
def gen(i,j):
    if j-i<2:return (0,)
    return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                 for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
R=gen(0,k)
assert len(set(R))==len(R)==742900
S=Counter(k-1-a.bit_count() for a in R if a&cb[0,2])
ears=sum(cb[i,i+2] for i in range(k-2))
assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(k-2)}
assert all(Counter(k-1-a.bit_count() for a in R if a&cb[i,i+2])==S for i in range(k-2))
A=[a for a in R if a.bit_count()>1]
del R
gen.cache_clear()
N=len(A); U=ct.c_uint64; J=ct.c_int; mask=(1<<64)-1
aa=(U*N)(*(a&mask for a in A));bb=(U*N)(*(a>>64 for a in A))
ts=[k-1-a.bit_count() for a in A]
del A
rf=(J*len(ch))(*(cb[k-1-j,k-1-i].bit_length()-1 for i,j in ch))

cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std;using U=uint64_t;
struct X{U a,b;};
static X un(X x,X y){return {x.a|y.a,x.b|y.b};}
static X inter(X x,X y){return {x.a&y.a,x.b&y.b};}
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static bool lessx(X x,X y){return x.b!=y.b?x.b<y.b:x.a<y.a;}
static bool eq(X x,X y){return x.a==y.a&&x.b==y.b;}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct V{X x;int w,n,h[14];U key;};
struct Key{int hot,n,id;long long sq;U key;};
struct Chunk{int word;U bits;};
struct Anchor{X x,e;int id,n;};
static vector<V> v;
static vector<int> live,bad,mass,rf;
static vector<char> gone;
static vector<Anchor> anchors;
static int B,H,L,M,checked,numeric,unsolved,ngroup;
static U lm;static X E;
static long long placements,removed;
static auto until=chrono::steady_clock::now();
static X refl(X x){
 X r{};for(int p=0;p<2;p++)for(U s=p?x.b:x.a;s;s&=s-1){
   int h=rf[64*p+__builtin_ctzll(s)];
   if(h<64)r.a|=U(1)<<h;else r.b|=U(1)<<(h-64);
 }return r;
}
// All successful fresh pool certificates, and the partial root
// certificate, are independently replayed before they can be used.
static bool pack(const vector<int>& P,int mode,bool root){
 array<int,128> load{}; long long sum=0;
 for(int i:P){const V& x=v[i];sum+=x.w;for(int z=0;z<x.n;z++)load[x.h[z]]+=x.w;}
 if(sum<=B){numeric++;return true;}
 vector<Key> order;order.reserve(P.size());
 for(int i:P){
   const V& x=v[i];int hot=0;long long sq=0;
   for(int z=0;z<x.n;z++){int d=load[x.h[z]];hot+=(100LL*d>=94LL*B);sq+=1LL*d*d;}
   order.push_back({hot,x.n,i,sq,x.key});
 }
 sort(order.begin(),order.end(),[&](const Key& x,const Key& y){
   if(mode==2&&x.n!=y.n)return x.n>y.n;
   if(x.hot!=y.hot)return x.hot>y.hot;
   if(mode==1&&x.n!=y.n)return x.n>y.n;
   if(x.sq!=y.sq)return x.sq>y.sq;return x.key<y.key;
 });
 vector<U> use(size_t(H)*L),nf(size_t(H)*M,~U(0));
 if(L%64)for(int h=0;h<H;h++)nf[h*M+M-1]=(U(1)<<(L%64))-1;
 vector<int> first(H),ends(1,0),missing;
 vector<Chunk> chunks;chunks.reserve(P.size());
 placements+=P.size();
 for(const Key& key:order){
   const V& x=v[key.id];int left=x.w,base=0;
   for(int z=0;z<x.n;z++)base=max(base,first[x.h[z]]);
   for(int m=base;m<M&&left;m++){
     U sel=~U(0);
     for(int z=0;z<x.n&&sel;z++)sel&=nf[x.h[z]*M+m];
     for(;sel&&left;sel&=sel-1){
       int j=64*m+__builtin_ctzll(sel);U mask=(j+1==L)?lm:~U(0),f=mask;
       for(int z=0;z<x.n&&f;z++)f&=~use[size_t(x.h[z])*L+j];
       if(!f)continue;
       int cnt=__builtin_popcountll(f);
       if(cnt>left){U r=f;for(int z=0;z<left;z++)r&=r-1;f^=r;cnt=left;}
       chunks.push_back({j,f});
       for(int z=0;z<x.n;z++){
          int h=x.h[z];U& u=use[size_t(h)*L+j];u|=f;
          if(u==mask){U& s=nf[h*M+m];s&=~(U(1)<<(j%64));
             if(!s&&m==first[h])while(first[h]<M&&!nf[h*M+first[h]])++first[h];}
       }
       left-=cnt;
     }
   }
   if(left&&!root)return false;
   if(left){bad.push_back(key.id);mass[key.id]=left;}
   ends.push_back(chunks.size());missing.push_back(left);
 }
 fill(use.begin(),use.end(),0);
 for(int u=0;u<(int)order.size();u++){
   const V& x=v[order[u].id];int count=0,last=-1;
   for(int z=ends[u];z<ends[u+1];z++){
      int j=chunks[z].word;U bits=chunks[z].bits;
      if(j<=last||j>=L||!bits||(j==L-1&&(bits&~lm)))abort();
      last=j;count+=__builtin_popcountll(bits);
      for(int p=0;p<2;p++)for(U s=p?x.x.b:x.x.a;s;s&=s-1){
         int h=64*p+__builtin_ctzll(s);U& used=use[size_t(h)*L+j];
         if(used&bits)abort();used|=bits;
      }
   }
   if(count+missing[u]!=x.w)abort();
 }
 checked++;return true;
}
static bool cover(X K,bool one){
 vector<int> Q;
 for(int i:live)if(hit(K,v[i].x))Q.push_back(i);
 if(!pack(Q,0,false)&&(!one||!pack(Q,2,false)))return false;
 X F=refl(K);
 int n=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
   if(sub(v[i].x,K)||sub(v[i].x,F)){gone[i]=1;return true;}return false;
 }),live.end());
 removed+=n-live.size();ngroup++;
 return true;
}
static void group(int l,int r){
 if(chrono::steady_clock::now()>=until)return;
 X K{};int n=0;
 for(int z=l;z<r;z++)if(!gone[anchors[z].id]){n++;K=un(K,anchors[z].x);}
 if(!n||cover(K,n==1))return;
 if(n==1){unsolved++;return;}
 int m=(l+r)/2;group(l,m);group(m,r);
}
extern "C" int init(int N,int nh,const U* a,const U* b,const int* w,const int* rev,
 U ea,U eb,int bound){
 B=bound;H=nh;E={ea,eb};rf.assign(rev,rev+H);L=(B+63)/64;M=(L+63)/64;
 lm=(B&63)?((U(1)<<(B&63))-1):~U(0);
 v.resize(N);live.clear();bad.clear();gone.assign(N,0);mass.assign(N,0);
 checked=numeric=unsolved=ngroup=0;placements=removed=0;
 for(int i=0;i<N;i++){
   V& x=v[i];x={{a[i],b[i]},w[i],0,{},mix(a[i]^mix(b[i]))};
   for(int p=0;p<2;p++)for(U s=p?b[i]:a[i];s;s&=s-1)x.h[x.n++]=64*p+__builtin_ctzll(s);
   if(w[i])live.push_back(i);
 }
 pack(live,2,true);return bad.size();
}
extern "C" int run(int block,double sec,long long* stats){
 until=chrono::steady_clock::now()+chrono::milliseconds((int)(sec*1000));
 anchors.clear();
 for(int i:bad)if(!gone[i]){
   X x=v[i].x,y=refl(x),e=inter(x,E),f=inter(y,E);
   if(lessx(f,e)||(eq(e,f)&&lessx(y,x))){x=y;e=f;}
   anchors.push_back({x,e,i,v[i].n});
 }
 sort(anchors.begin(),anchors.end(),[](const Anchor& x,const Anchor& y){
   if(!eq(x.e,y.e))return lessx(x.e,y.e);
   if(x.n!=y.n)return x.n<y.n;return lessx(x.x,y.x);
 });
 for(int l=0;l<(int)anchors.size()&&chrono::steady_clock::now()<until;){
   int r=l+1;
   while(r<(int)anchors.size()&&r-l<block&&eq(anchors[r].e,anchors[l].e))r++;
   group(l,r);l=r;
 }
 int left=0;long long deficit=0;
 for(int i:bad)if(!gone[i]){left++;deficit+=mass[i];}
 stats[0]=ngroup;stats[1]=checked;stats[2]=numeric;stats[3]=unsolved;
 stats[4]=removed;stats[5]=placements;stats[6]=deficit;stats[7]=live.size();
 return left;
}
'''
end=time.monotonic()+272
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"fresh.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-shared","-fPIC","-o",so],input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    stats=(ct.c_longlong*8)()
    Lstar=sum(n*(t+1)*2**t for t,n in S.items())
    assert Lstar==4**12
    gap=4096
    w=(J*N)(*((t+1)*2**t//4 for t in ts))
    s=time.monotonic()
    bad=lib.init(N,len(ch),aa,bb,w,rf,U(ears&mask),U(ears>>64),(Lstar-gap)//4)
    print("k14 limit, no singleton: target",Lstar-gap,"root incomplete",bad,
          "root replay seconds",round(time.monotonic()-s,2),flush=True)
    for block,cap in [(8,70),(5,76),(3,72),(1,38)]:
        sec=min(cap,end-time.monotonic())
        if not bad or sec<1:break
        s=time.monotonic()
        bad=lib.run(block,ct.c_double(sec),stats)
        print("incomplete",bad,"groups/replays/simple/failed singles/removed/placements/missing units/live",
              list(stats),"seconds",round(time.monotonic()-s,2),flush=True)
    if not bad:
        # W(m,1)=C_m and W(m,t+1)/W(m,t) < 2(t+2)/(t+1).
        # Thus a singleton-free clique has at most (Lstar-gap)*C_m/4
        # fillings. Each factor C_{r+1}/C_r increases with r.
        def sufficient(m):
            return 4*prod(2*(2*(m+j)-1) for j in range(1,k-2)) >= (
                (Lstar-gap)*prod(m+j+1 for j in range(1,k-2)))
        hi=1
        while not sufficient(hi):hi*=2
        l=0
        while hi-l>1:
            mid=(hi+l)//2
            if sufficient(mid):hi=mid
            else:l=mid
        assert sufficient(hi) and not sufficient(hi-1)
        print("EXACT k14 limit",Lstar,"singleton-free upper",Lstar-gap,
              "ALL finite n >=",k+hi,"certified, m cutoff",hi,flush=True)
    else:
        print("Not certified: the outstanding root assignments are not a clique.",flush=True)
```
