```python
from functools import cache
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time

def C(j):
    return comb(2*j,j)//(j+1)

def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

k=14
ch=[(i,j) for i in range(k) for j in range(i+2,k)]
cb={e:1<<h for h,e in enumerate(ch)}
@cache
def gen(i,j):
    if j-i<2: return (0,)
    return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                 for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
R=gen(0,k)
assert len(set(R))==len(R)==C(k-1)
def t(a): return k-1-a.bit_count()
S=Counter(t(a) for a in R if a&cb[0,2])
for i in range(k-2):
    assert Counter(t(a) for a in R if a&cb[i,i+2])==S
assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(k-2)}
H=Counter(map(t,R))
for m in (1,2,3,7,16,50):
    f={j:W(m,j) for j in H}
    assert all(w==sum((-1)**b*comb(j-b,b)*C(m+j-1-b) for b in range(j//2+1))
               for j,w in f.items())
    assert sum(H[j]*f[j] for j in H)==C(k+m-2)
    assert sum(S[j]*f[j] for j in S)==C(k+m-3)
A=[a for a in R if a.bit_count()>1]
del R
gen.cache_clear()
print("k",k,"nonsingleton",len(A),"star histogram",sorted(S.items()),flush=True)

# At n=15 every trace has unit weight. Give each bin a level from
# the star histogram. If a level-t trace only uses a bin of level >=t,
# the same packing certifies every upper tail, hence every n>=15.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
struct X{U a,b;};
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static U hashv(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct V{X x;int t,n,hs[14],start;U key;};
static vector<V> v;
static vector<int> live,base,loc,linkv,head,order0,bad;
static vector<U> avail,idx;
static int B,H,L,M,lastbad,lastmoves;
static U lm;
static long long verified;
static int livebad(){int n=0;for(int i:live)n+=base[i]<0;return n;}
static void occupy(int i,int p){
 const V& x=v[i];int j=p>>6;U b=U(1)<<(p&63),jb=U(1)<<(j&63);
 for(int z=0;z<x.n;z++){
   int h=x.hs[z];U& f=avail[h*L+j];
   if(!(f&b))abort();
   f^=b;if(!f)idx[h*M+(j>>6)]&=~jb;
 }
 linkv[i]=head[p];head[p]=i;loc[i]=p;
}
static void unplace(int i,int p){
 const V& x=v[i];int j=p>>6;U b=U(1)<<(p&63),jb=U(1)<<(j&63);
 for(int z=0;z<x.n;z++){
    int h=x.hs[z];avail[h*L+j]|=b;idx[h*M+(j>>6)]|=jb;
 }
 int *ptr=&head[p];while(*ptr!=i){if(*ptr<0)abort();ptr=&linkv[*ptr];}
 *ptr=linkv[i];loc[i]=-1;
}
static int findbin(int i){
 const V& x=v[i];int from=x.start,j0=from>>6,m0=j0>>6;
 for(int m=m0;m<M;m++){
    U sel=(m==m0)?(~U(0)<<(j0&63)):~U(0);
    for(int z=0;z<x.n && sel;z++)sel&=idx[x.hs[z]*M+m];
    for(;sel;sel&=sel-1){
       int j=64*m+__builtin_ctzll(sel);
       U f=(j==j0)?(~U(0)<<(from&63)):~U(0);
       for(int z=0;z<x.n && f;z++)f&=avail[x.hs[z]*L+j];
       if(f)return 64*j+__builtin_ctzll(f);
    }
 }
 return -1;
}
static bool relocate(int i,int tries){
 const V& x=v[i];U state=x.key;int range=B-x.start;
 if(!range)return false;
 for(int it=0;it<tries;it++){
   state=hashv(state);int p=x.start+int(state%(unsigned)range),one=-1;
   for(int j=head[p];j!=-1;j=linkv[j])if(hit(x.x,v[j].x)){
      if(one>=0){one=-2;break;}one=j;
   }
   if(one==-2)continue;
   if(one>=0){
      int d=findbin(one);if(d<0)continue;
      unplace(one,p);occupy(one,d);
   }
   occupy(i,p);++lastmoves;return true;
 }
 return false;
}
static void check(const vector<int>& P){
 vector<X> unions(B,{0,0});
 for(int i:P){
    int p=loc[i];if(p<v[i].start||p>=B||hit(unions[p],v[i].x))abort();
    unions[p].a|=v[i].x.a;unions[p].b|=v[i].x.b;
 }
 verified++;
}
// Inherit the previous partial packing where possible. Refresh its
// bin assignment on the entire residual, never on a restricted pool.
static int pack(const vector<int>& P,bool inherit,int tries,bool refresh){
 head.assign(B,-1);avail.assign(size_t(H)*L,~U(0));idx.assign(size_t(H)*M,~U(0));
 for(int h=0;h<H;h++){
   avail[h*L+L-1]=lm;
   if(L&63)idx[h*M+M-1]=(U(1)<<(L&63))-1;
 }
 vector<int> pending;pending.reserve(P.size());
 for(int i:P){loc[i]=-1;if(inherit && base[i]>=0)occupy(i,base[i]);else pending.push_back(i);}
 bad.clear();lastmoves=0;
 for(int i:pending){
   int p=findbin(i);
   if(p>=0)occupy(i,p);
   else bad.push_back(i);
 }
 int n=0;
 for(int i:bad){
   int p=findbin(i);
   if(p>=0)occupy(i,p);
   else if(!relocate(i,tries)){
      bad[n++]=i;
      if(!refresh)return 1;
   }
 }
 bad.resize(n);
 if(!n)check(P);
 if(refresh)for(int i:P)base[i]=loc[i];
 return n;
}
extern "C" int init(int N,int nh,const U* a,const U* b,const int* levels,
 int bound,const int* cutoff,int mint,int tries){
 H=nh;B=bound;L=(B+63)/64;M=(L+63)/64;
 lm=(B&63)?((U(1)<<(B&63))-1):~U(0);
 v.resize(N);live.clear();verified=0;
 base.assign(N,-1);loc.resize(N);linkv.resize(N);
 array<int,128> load{};
 for(int i=0;i<N;i++){
    V& x=v[i];x={{a[i],b[i]},levels[i],0,{},cutoff[levels[i]],hashv(a[i]^hashv(b[i]))};
    for(U u=x.x.a;u;u&=u-1)x.hs[x.n++]=__builtin_ctzll(u);
    for(U u=x.x.b;u;u&=u-1)x.hs[x.n++]=64+__builtin_ctzll(u);
    if(x.t>=mint){
       live.push_back(i);for(int z=0;z<x.n;z++)load[x.hs[z]]++;
    }
 }
 vector<long long> score(N);
 for(int i:live){
    V& x=v[i];sort(x.hs,x.hs+x.n,[&](int a,int b){return load[a]>load[b];});
    for(int z=0;z<x.n;z++)score[i]+=1LL*load[x.hs[z]]*load[x.hs[z]];
 }
 sort(live.begin(),live.end(),[&](int i,int j){
    if(v[i].n!=v[j].n)return v[i].n>v[j].n;
    if(score[i]!=score[j])return score[i]>score[j];return v[i].key<v[j].key;
 });
 return pack(live,false,tries,true);
}
extern "C" int repair(int tries){return pack(live,true,tries,true);}
extern "C" int peel(U a,U b,U c,U d,int tries,int fresh){
 X K{a,b},F{c,d},actual{};int cnt=0;
 for(int i:live)if(sub(v[i].x,K)){
   cnt++;actual.a|=v[i].x.a;actual.b|=v[i].x.b;
 }
 if(!cnt)return 0;
 vector<int> Q;Q.reserve(live.size());
 for(int i:live)if(hit(actual,v[i].x))Q.push_back(i);
 if(pack(Q,true,tries,false) && (!fresh || pack(Q,false,tries,false)))return -1;
 int old=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
    return sub(v[i].x,K)||sub(v[i].x,F);
 }),live.end());
 return old-live.size();
}
extern "C" int active(){return live.size();}
extern "C" int ver(){return (int)verified;}
'''
U=ct.c_uint64
J=ct.c_int
N=len(A);lo=(1<<64)-1
aa=(U*N)(*(a&lo for a in A));bb=(U*N)(*(a>>64 for a in A));tt=(J*N)(*map(t,A))
del A
rev=[cb[k-1-j,k-1-i] for i,j in ch]
def palette(tips,span):
    hs=[h for h,(i,j) in enumerate(ch) if j-i<=span and any(i<u<j for u in tips)]
    return sum(1<<h for h in hs),sum(rev[h] for h in hs)

def test(lib,tag,q,graded,deadline):
    B=sum(n for j,n in S.items() if j>=q)
    cutoff=(J*k)(*(B-sum(n for j,n in S.items() if j>=max(t0,q))
                    if graded else 0 for t0 in range(k)))
    start=time.monotonic()
    bad=lib.init(N,len(ch),aa,bb,tt,B,cutoff,q,4)
    print(tag,"q",q,"bound",B,"active",lib.active(),"initial bad",bad,
          "s",round(time.monotonic()-start,2),flush=True)
    for p,span in [(1,k),(2,5),(2,k),(3,4),(3,7),(3,k),(4,5),(4,k)]:
        if not bad or time.monotonic()>deadline-2:break
        start=time.monotonic();cnt=fail=removed=0
        for tips in combinations(range(1,k-1),p):
            if tips>tuple(k-1-u for u in reversed(tips)):continue
            if time.monotonic()>deadline-1:break
            a,f=palette(tips,span)
            r=lib.peel(U(a&lo),U(a>>64),U(f&lo),U(f>>64),24,int(p<=2))
            if r>0:cnt+=1;removed+=r
            elif r<0:fail+=1
        bad=lib.repair(48)
        print(tag,p,span,"groups",cnt,"failed",fail,"removed",removed,
              "remaining",lib.active(),"bad",bad,"verified packs",lib.ver(),
              "s",round(time.monotonic()-start,2),flush=True)
    if not bad:
        print("EXACT",tag,"all tails >=" if graded else "tail =",q,
              "bounds",[(j,sum(n for u,n in S.items() if u>=j))
                        for j in (range(q,k-1) if graded else [q])],flush=True)
        return True
    print("UNRESOLVED",tag,q,flush=True)
    return False

end=time.monotonic()+263
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"repair.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-shared","-fPIC","-o",so],input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    all_n=test(lib,"graded-k14",1,True,min(end,time.monotonic()+135))
    if not all_n and time.monotonic()<end-12:
        test(lib,"n15-k14",1,False,min(end,time.monotonic()+85))
    if not all_n and time.monotonic()<end-8:
        test(lib,"upper-graded-k14",4,True,end)
```
