```python
from functools import cache, reduce
from itertools import combinations
from collections import Counter
from math import comb, gcd
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time

k=14
ch=[(i,j) for i in range(k) for j in range(i+2,k)]
cb={e:1<<h for h,e in enumerate(ch)}
@cache
def gen(i,j):
    if j-i<2: return (0,)
    return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                 for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
R=gen(0,k)
assert len(set(R))==len(R)==742900
S=Counter(k-1-a.bit_count() for a in R if a&cb[0,2])
for i in range(k-2):
    assert Counter(k-1-a.bit_count() for a in R if a&cb[i,i+2])==S
assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(k-2)}
A=[a for a in R if a.bit_count()>=2]
del R
gen.cache_clear()
N=len(A); U=ct.c_uint64; J=ct.c_int; lo=(1<<64)-1
aa=(U*N)(*(a&lo for a in A));bb=(U*N)(*(a>>64 for a in A))
tt=[k-1-a.bit_count() for a in A]
del A
rev=[cb[k-1-j,k-1-i] for i,j in ch]
def palette(tips,span):
    hs=[h for h,(i,j) in enumerate(ch) if j-i<=span and any(i<u<j for u in tips)]
    return sum(1<<h for h in hs),sum(rev[h] for h in hs)

# Every successful packing is checked a second time from the actual
# trace masks and the exact chunks of bin assignments. Recomputing
# local chord loads is important in a pool with one very large star.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std; using U=uint64_t;
struct X{U a,b;};
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct V{X x;int n,w,h[14];U key;};
struct Key{int hot,n,id;long long sq;U key;};
struct Chunk{int word;U positions;};
static vector<V> v;
static vector<int> live;
static int B,H,L,M,checked,nofail,failed;
static U lm;
static int pack(const vector<int>& P,int mode,bool full){
 array<int,128> load{}; long long sum=0;
 for(int i:P){
    const V& x=v[i];sum+=x.w;
    for(int z=0;z<x.n;z++)load[x.h[z]]+=x.w;
 }
 if(sum<=B){nofail++;return 0;}
 vector<Key> order;order.reserve(P.size());
 for(int i:P){
   const V& x=v[i];int hot=0;long long sq=0;
   for(int z=0;z<x.n;z++){int d=load[x.h[z]];hot+=(100LL*d>=94LL*B);sq+=1LL*d*d;}
   order.push_back({hot,x.n,i,sq,x.key});
 }
 sort(order.begin(),order.end(),[&](const Key& x,const Key& y){
   if(mode==2 && x.n!=y.n)return x.n>y.n;
   if(x.hot!=y.hot)return x.hot>y.hot;
   if(mode==1 && x.n!=y.n)return x.n>y.n;
   if(x.sq!=y.sq)return x.sq>y.sq;
   return x.key<y.key;
 });
 vector<U> use(size_t(H)*L),nf(size_t(H)*M,~U(0));
 if(L%64)for(int h=0;h<H;h++)nf[h*M+M-1]=(U(1)<<(L%64))-1;
 vector<int> start(H),offset(1,0);
 vector<Chunk> chunks;chunks.reserve(P.size());
 int bad=0;
 for(const Key& key:order){
   const V& x=v[key.id];int left=x.w,base=0;
   for(int z=0;z<x.n;z++)base=max(base,start[x.h[z]]);
   for(int m=base;m<M && left;m++){
     U sel=~U(0);for(int z=0;z<x.n && sel;z++)sel&=nf[x.h[z]*M+m];
     for(;sel && left;sel&=sel-1){
       int j=64*m+__builtin_ctzll(sel);U mask=(j+1==L)?lm:~U(0),f=mask;
       for(int z=0;z<x.n && f;z++)f&=~use[x.h[z]*L+j];
       if(!f)continue;
       int cnt=__builtin_popcountll(f);
       if(cnt>left){U r=f;for(int z=0;z<left;z++)r&=r-1;f^=r;cnt=left;}
       chunks.push_back({j,f});
       for(int z=0;z<x.n;z++){
          int h=x.h[z];U& u=use[h*L+j];u|=f;
          if(u==mask){U& s=nf[h*M+m];s&=~(U(1)<<(j%64));
             if(!s && m==start[h])while(start[h]<M && !nf[h*M+start[h]])++start[h];}
       }
       left-=cnt;
     }
   }
   offset.push_back(chunks.size());
   if(left){++bad;if(!full){failed++;return bad;}}
 }
 if(bad){failed++;return bad;}
 // Independent replay, reading chord bits from the masks rather than h[].
 fill(use.begin(),use.end(),0);
 for(int u=0;u<(int)order.size();u++){
   const V& x=v[order[u].id];int count=0,last=-1;
   for(int z=offset[u];z<offset[u+1];z++){
      int j=chunks[z].word;U bits=chunks[z].positions;
      if(j<=last || j>=L || !bits || (j==L-1 && (bits&~lm)))abort();
      last=j;count+=__builtin_popcountll(bits);
      for(int part=0;part<2;part++)for(U s=part?x.x.b:x.x.a;s;s&=s-1){
         int h=64*part+__builtin_ctzll(s);U& used=use[h*L+j];
         if(used&bits)abort();used|=bits;
      }
   }
   if(count!=x.w)abort();
 }
 checked++;return 0;
}
extern "C" void init(int N,int nh,const U* a,const U* b,const int* w,int bound){
 B=bound;H=nh;L=(B+63)/64;M=(L+63)/64;lm=(B&63)?((U(1)<<(B&63))-1):~U(0);
 checked=nofail=failed=0;v.resize(N);live.clear();
 for(int i=0;i<N;i++){
    V& x=v[i];x={{a[i],b[i]},0,w[i],{},mix(a[i]^mix(b[i]))};
    for(U s=a[i];s;s&=s-1)x.h[x.n++]=__builtin_ctzll(s);
    for(U s=b[i];s;s&=s-1)x.h[x.n++]=64+__builtin_ctzll(s);
    if(w[i])live.push_back(i);
 }
}
extern "C" int root(){return pack(live,2,true);}
extern "C" int peel(U a,U b,U c,U d){
 X K{a,b},F{c,d},act{};int cnt=0;
 for(int i:live)if(sub(v[i].x,K)){
   cnt++;act.a|=v[i].x.a;act.b|=v[i].x.b;
 }
 if(!cnt)return 0;
 vector<int> Q;
 for(int i:live)if(hit(act,v[i].x))Q.push_back(i);
 if(pack(Q,0,false) && pack(Q,2,false))return -1;
 int old=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
   return sub(v[i].x,K)||sub(v[i].x,F);
 }),live.end());
 return old-live.size();
}
extern "C" void stats(int* s){
 s[0]=live.size();s[1]=checked;s[2]=nofail;s[3]=failed;
}
'''
def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

def test(lib,tag,deadline):
    if tag=="limit":
        d={t:(t+1)*2**t for t in S}
    elif isinstance(tag,str):
        n=int(tag[1:])
        d={t:W(n-k,t) for t in S}
    else:
        d={t:int(t>=tag) for t in S}
    G=reduce(gcd,d.values())
    B=sum(S[t]*d[t] for t in S)
    if tag=="limit":assert B==4**12
    if isinstance(tag,str) and tag.startswith("n"):
        n=int(tag[1:]);assert B==comb(2*(n-3),n-3)//(n-2)
    w=(J*N)(*(d[t]//G for t in tt))
    lib.init(N,len(ch),aa,bb,w,B//G)
    s=time.monotonic();bad=lib.root()
    print(tag,"bound",B,"scale",G,"initial-unpacked",bad,"s",round(time.monotonic()-s,2),flush=True)
    stats=(J*4)()
    # span k-2 deliberately excludes the long chord (0,k-1).
    # All anchors containing that chord have t=1; including them in
    # a group too soon makes its meeting pool contain the full t=1 layer.
    stages=[(1,k-2),(1,k),(2,4),(2,6),(2,k-2),(2,k),(3,4),(3,6),(3,k-2)]
    for p,span in stages:
        if not bad or time.monotonic()>=deadline-2:break
        s=time.monotonic();won=failed=removed=0
        for tips in combinations(range(1,k-1),p):
            if tips>tuple(k-1-u for u in reversed(tips)):continue
            if time.monotonic()>=deadline-2:break
            K,F=palette(tips,span)
            r=lib.peel(U(K&lo),U(K>>64),U(F&lo),U(F>>64))
            if r>0:won+=1;removed+=r
            elif r<0:failed+=1
        bad=lib.root()
        lib.stats(stats)
        print(tag,p,span,"groups",won,"failed",failed,"removed",removed,
              "bad",bad,"live/replayed/simple/failed",list(stats),
              "s",round(time.monotonic()-s,2),flush=True)
    print("EXACT" if not bad else "UNRESOLVED","k14",tag,"ear bound",B,flush=True)
    return not bad

end=time.monotonic()+267
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"weighted.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-shared","-fPIC","-o",so],input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    for tag,cap in [("limit",66),(5,12),(4,18),(3,24),(2,35),("n15",65),("n16",42)]:
        if time.monotonic()>=end-4:break
        test(lib,tag,min(end,time.monotonic()+cap))
```
