```python
from functools import cache, reduce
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
ears=sum(cb[i,i+2] for i in range(k-2))
assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(k-2)}
for i in range(k-2):
    assert Counter(k-1-a.bit_count() for a in R if a&cb[i,i+2])==S
A=[a for a in R if a.bit_count()>=2]
del R
gen.cache_clear()
N=len(A); U=ct.c_uint64; J=ct.c_int; low=(1<<64)-1
aa=(U*N)(*(a&low for a in A));bb=(U*N)(*(a>>64 for a in A))
tt=[k-1-a.bit_count() for a in A]
del A

# Keep all already assigned weight, including partially packed traces.
# For a deferred group, intersect its meeting pool with the current
# residual, restrict the root assignment to that pool, then insert
# only the missing weight. Splitting a failed group is always safe.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;
struct X{U a,b;};
static X join(X x,X y){return {x.a|y.a,x.b|y.b};}
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct V{X x;int w,n,h[14],start,end,miss;};
struct Chunk{int word;U bits;};
static vector<V> v;
static vector<int>P,bad,order;
static vector<char> gone;
static vector<Chunk> basec,extra;
static vector<U> use,nf;
static vector<int> first;
static int B,H,L,M,G,passes;
static U lm;static X E;
static long long calls,checked,peeled,groups,freshes;
using Clock=chrono::steady_clock;
static Clock::time_point deadline;

static void reset(){
 use.assign(size_t(H)*L,0);
 nf.assign(size_t(H)*M,~U(0));
 if(L%64)for(int h=0;h<H;h++)nf[h*M+M-1]=(U(1)<<(L%64))-1;
 first.assign(H,0);
}
static void mark(int h,int j,U b){
 U& used=use[size_t(h)*L+j];if(used&b)abort();used|=b;
 if(used==((j+1==L)?lm:~U(0))){
   int m=j>>6;U& z=nf[h*M+m];z&=~(U(1)<<(j&63));
   if(!z && first[h]==m)while(first[h]<M&&!nf[h*M+first[h]])++first[h];
 }
}
static int insert(int i,int left,vector<Chunk>& c){
 const V& x=v[i];
 int start=0;for(int z=0;z<x.n;z++)start=max(start,first[x.h[z]]);
 for(int m=start;m<M&&left;m++){
   U sel=~U(0);
   for(int z=0;z<x.n&&sel;z++)sel&=nf[x.h[z]*M+m];
   for(;sel&&left;sel&=sel-1){
     int j=64*m+__builtin_ctzll(sel);U f=j+1==L?lm:~U(0);
     for(int z=0;z<x.n&&f;z++)f&=~use[size_t(x.h[z])*L+j];
     if(!f)continue;
     int cnt=__builtin_popcountll(f);
     if(cnt>left){U r=f;for(int z=0;z<left;z++)r&=r-1;f^=r;cnt=left;}
     c.push_back({j,f});
     for(int z=0;z<x.n;z++)mark(x.h[z],j,f);
     left-=cnt;
   }
 }
 return left;
}
static void replay(int i,const vector<Chunk>& chunks,int a,int b,int expected){
 int cnt=0,prev=-1;const V& x=v[i];
 for(int z=a;z<b;z++){
   int j=chunks[z].word;U bits=chunks[z].bits;
   if(j<=prev||j>=L||!bits||(j+1==L&&(bits&~lm)))abort();
   prev=j;cnt+=__builtin_popcountll(bits);
   for(int p=0;p<2;p++)for(U s=p?x.x.b:x.x.a;s;s&=s-1){
     int h=64*p+__builtin_ctzll(s);U& left=use[size_t(h)*L+j];
     if(left&bits)abort();left|=bits;
   }
 }
 if(cnt!=expected)abort();
}
static void sortlocal(vector<int>& I,bool root){
 array<int,128> load{};for(int i:I)for(int z=0;z<v[i].n;z++)load[v[i].h[z]]+=v[i].w;
 struct Key{int hot,n,id;long long sq;U hash;};
 vector<Key> K;K.reserve(I.size());
 for(int i:I){
   const V& x=v[i];int hot=0;long long s=0;
   for(int z=0;z<x.n;z++){int d=load[x.h[z]];hot+=(100LL*d>=94LL*B);s+=1LL*d*d;}
   K.push_back({hot,x.n,i,s,mix(x.x.a^mix(x.x.b))});
 }
 sort(K.begin(),K.end(),[&](const Key& x,const Key& y){
   if(root&&x.n!=y.n)return x.n>y.n;
   if(x.hot!=y.hot)return x.hot>y.hot;
   if(x.sq!=y.sq)return x.sq>y.sq;return x.hash<y.hash;
 });
 for(int j=0;j<(int)I.size();j++)I[j]=K[j].id;
}
static bool cover(X K,bool allowfresh){
 ++calls;vector<int> Q,needs;
 X touched{};
 for(int i:P)if(!gone[i]&&hit(K,v[i].x)){
   Q.push_back(i);if(v[i].miss){needs.push_back(i);touched=join(touched,v[i].x);}
 }
 if(needs.empty())return true;
 reset();
 for(int i:Q){
   const V& x=v[i];
   for(int p=0;p<2;p++)for(U s=p?(x.x.b&touched.b):(x.x.a&touched.a);s;s&=s-1){
     int h=64*p+__builtin_ctzll(s);
     for(int c=x.start;c<x.end;c++)mark(h,basec[c].word,basec[c].bits);
   }
 }
 extra.clear();vector<int> offs(1,0);bool ok=true;
 for(int i:needs){
   if(insert(i,v[i].miss,extra)){ok=false;break;}
   offs.push_back(extra.size());
 }
 if(ok){
   fill(use.begin(),use.end(),0);
   for(int i:Q)replay(i,basec,v[i].start,v[i].end,v[i].w-v[i].miss);
   for(int j=0;j<(int)needs.size();j++)replay(needs[j],extra,offs[j],offs[j+1],v[needs[j]].miss);
   checked++;return true;
 }
 if(!allowfresh||Clock::now()>deadline)return false;
 freshes++;sortlocal(Q,false);reset();extra.clear();offs.assign(1,0);
 for(int i:Q){
   if(insert(i,v[i].w,extra))return false;
   offs.push_back(extra.size());
 }
 fill(use.begin(),use.end(),0);
 for(int j=0;j<(int)Q.size();j++)replay(Q[j],extra,offs[j],offs[j+1],v[Q[j]].w);
 checked++;return true;
}
static void group(int l,int r,bool last){
 if(Clock::now()>deadline)return;
 X K{};int n=0;
 for(int j=l;j<r;j++)if(!gone[order[j]]){K=join(K,v[order[j]].x);n++;}
 if(!n)return;
 if(cover(K,last&&n==1)){
   // If a clique contains any nonempty trace contained in K, every
   // vertex of that clique, including its anchor, belongs to Q.
   for(int i:P)if(!gone[i]&&sub(v[i].x,K)){gone[i]=1;peeled++;}
   groups++;
 }else if(n>1){
   int m=(l+r)/2;group(l,m,last);group(m,r,last);
 }
}
extern "C" int init(int N,int nh,const U* a,const U* b,const int* w,int bound,U ea,U eb){
 H=nh;B=bound;L=(B+63)/64;M=(L+63)/64;lm=(B&63)?((U(1)<<(B&63))-1):~U(0);
 E={ea,eb};v.resize(N);gone.assign(N,0);P.clear();bad.clear();basec.clear();
 calls=checked=peeled=groups=freshes=passes=0;
 for(int i=0;i<N;i++){
   V& x=v[i];x={{a[i],b[i]},w[i],0,{},0,0,0};
   for(int p=0;p<2;p++)for(U s=p?b[i]:a[i];s;s&=s-1)x.h[x.n++]=64*p+__builtin_ctzll(s);
   if(w[i])P.push_back(i);
 }
 sortlocal(P,true);reset();
 for(int i:P){
   V& x=v[i];x.start=basec.size();x.miss=insert(i,x.w,basec);x.end=basec.size();
   if(x.miss)bad.push_back(i);
 }
 fill(use.begin(),use.end(),0);
 for(int i:P)replay(i,basec,v[i].start,v[i].end,v[i].w-v[i].miss);
 return bad.size();
}
extern "C" int step(int block,int last,double seconds,long long* st){
 deadline=Clock::now()+chrono::milliseconds((int)(1000*seconds));passes++;
 order.clear();for(int i:bad)if(!gone[i])order.push_back(i);
 sort(order.begin(),order.end(),[&](int i,int j){
   X x=v[i].x,y=v[j].x;
   if((x.b&E.b)!=(y.b&E.b))return (x.b&E.b)<(y.b&E.b);
   if((x.a&E.a)!=(y.a&E.a))return (x.a&E.a)<(y.a&E.a);
   if(x.b!=y.b)return x.b<y.b;return x.a<y.a;
 });
 for(int l=0;l<(int)order.size()&&Clock::now()<deadline;l+=block)
   group(l,min(l+block,(int)order.size()),last);
 int n=0;long long missing=0;for(int i:bad)if(!gone[i]){n++;missing+=v[i].miss;}
 st[0]=calls;st[1]=checked;st[2]=groups;st[3]=peeled;st[4]=freshes;st[5]=missing;
 return n;
}
'''
def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

def run(lib,tag,end):
    if tag=="limit":
        d={t:(t+1)*2**t for t in S}
    elif isinstance(tag,int):
        d={t:W(tag-k,t) for t in S}
    else:
        d={t:int(t>=int(tag[1:])) for t in S}
    g=reduce(gcd,d.values())
    B=sum(S[t]*w for t,w in d.items())
    if tag=="limit":assert B==4**12
    if isinstance(tag,int):assert B==comb(2*(tag-3),tag-3)//(tag-2)
    w=(J*N)(*(d[t]//g for t in tt))
    s=time.monotonic()
    bad=lib.init(N,len(ch),aa,bb,w,B//g,U(ears&low),U(ears>>64))
    print(tag,"root verified","bound",B,"scale",g,"incomplete",bad,"s",round(time.monotonic()-s,2),flush=True)
    stats=(ct.c_longlong*6)()
    for block,fresh,cap in [(16,0,25),(8,1,55),(2,1,40)]:
        sec=min(cap,end-time.monotonic())
        if not bad or sec<1:break
        s=time.monotonic()
        bad=lib.step(block,fresh,ct.c_double(sec),stats)
        print(tag,"remaining incomplete",bad,"pools/replayed/groups/peeled/fresh/missing",
              list(stats),"s",round(time.monotonic()-s,2),flush=True)
    print("EXACT" if not bad else "UNRESOLVED","k14",tag,"ear objective",B,flush=True)

end=time.monotonic()+261
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"inherit.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-shared","-fPIC","-o",so],input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    for tag,cap in [("limit",117),("q3",42),(16,69),(15,35)]:
        if time.monotonic()>end-6:break
        run(lib,tag,min(end,time.monotonic()+cap))
```
