```python
from functools import cache
from collections import Counter
from itertools import combinations
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time

k=14
ch=[(i,j) for i in range(k) for j in range(i+2,k)]
cb={e:1<<h for h,e in enumerate(ch)}
@cache
def gen(i,j):
    if j-i<2:return (0,)
    return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                 for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
R=gen(0,k)
assert len(R)==len(set(R))==742900
S=Counter(k-1-a.bit_count() for a in R if a&cb[0,2])
for j in range(k-2):
    assert Counter(k-1-a.bit_count() for a in R if a&cb[j,j+2])==S
assert {a for a in R if a.bit_count()==1}=={cb[j,j+2] for j in range(k-2)}
A=[a for a in R if a.bit_count()>1]
del R
gen.cache_clear()
N=len(A); U=ct.c_uint64; J=ct.c_int; lo=(1<<64)-1
aa=(U*N)(*(a&lo for a in A));bb=(U*N)(*(a>>64 for a in A))
tt=(J*N)(*(k-1-a.bit_count() for a in A))
del A
rev=[cb[k-1-j,k-1-i] for i,j in ch]
def palette(tips,span):
    hs=[h for h,(i,j) in enumerate(ch) if j-i<=span and any(i<u<j for u in tips)]
    return sum(1<<h for h in hs),sum(rev[h] for h in hs)

# Unit demands: independently check the final bin of each trace against
# the union of actual chords assigned there. Lazy pair indices skip a word
# only after the two constituent chords have no common free bin in it.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std;using U=uint64_t;
struct X{U a,b;};
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static X un(X x,X y){return {x.a|y.a,x.b|y.b};}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct V{X x;int n;unsigned char hs[14];U hash;};
struct Key{int hot,n,id;long long sq;U hash;};
static vector<V> v;
static vector<int> live;
static int B,H,L,M,checked,simple,failed;
static U lm;
static int pack(const vector<int>& P,int mode,bool full){
 if((int)P.size()<=B){simple++;return 0;}
 array<int,128> load{};
 for(int i:P)for(int z=0;z<v[i].n;z++)load[v[i].hs[z]]++;
 vector<Key> K;K.reserve(P.size());
 for(int i:P){
   const V& x=v[i];int hot=0;long long s=0;
   for(int z=0;z<x.n;z++){int d=load[x.hs[z]];hot+=(100LL*d>=94LL*B);s+=1LL*d*d;}
   K.push_back({hot,x.n,i,s,x.hash});
 }
 sort(K.begin(),K.end(),[&](const Key& x,const Key& y){
   if(mode==2&&x.n!=y.n)return x.n>y.n;
   if(x.hot!=y.hot)return x.hot>y.hot;
   if(mode==1&&x.n!=y.n)return x.n>y.n;
   if(x.sq!=y.sq)return x.sq>y.sq;return x.hash<y.hash;
 });
 vector<U> avail(size_t(H)*L,~U(0)),idx(size_t(H)*M,~U(0));
 vector<int> first(H),pos(K.size(),-1),pairid(H*H,-1);
 vector<U> pix;vector<int> pf;
 for(int h=0;h<H;h++){
   avail[h*L+L-1]=lm;
   if(L&63)idx[h*M+M-1]=(U(1)<<(L&63))-1;
 }
 int bad=0;
 for(int y=0;y<(int)K.size();y++){
    const V& x=v[K[y].id];int u=x.hs[0],w=x.hs[1];
    if(load[u]<load[w])swap(u,w);
    int base=max(first[u],first[w]);
    for(int z=2;z<x.n;z++){
       int h=x.hs[z];base=max(base,first[h]);
       if(load[h]>load[w]){w=h;if(load[u]<load[w])swap(u,w);}
    }
    int pair=min(u,w)*H+max(u,w),id=pairid[pair];
    if(id<0){
       id=pairid[pair]=pf.size();pf.push_back(0);
       pix.resize(size_t(id+1)*M,~U(0));
    }
    base=max(base,pf[id]);int p=-1;
    for(int m=base;m<M&&p<0;m++){
       U& allowed=pix[id*M+m];
       U s=allowed&idx[u*M+m]&idx[w*M+m];
       for(int z=0;z<x.n&&s;z++)s&=idx[x.hs[z]*M+m];
       for(;s;s&=s-1){
         int j=64*m+__builtin_ctzll(s);
         U f=avail[u*L+j]&avail[w*L+j];
         if(!f){allowed&=~(U(1)<<(j&63));continue;}
         for(int z=0;z<x.n&&f;z++)f&=avail[x.hs[z]*L+j];
         if(f){p=64*j+__builtin_ctzll(f);break;}
       }
       if(m==pf[id] && !(allowed&idx[u*M+m]&idx[w*M+m]))++pf[id];
    }
    if(p<0){if(!full){failed++;return 1;}bad++;continue;}
    pos[y]=p;U b=U(1)<<(p&63);int j=p>>6,m=j>>6;
    for(int z=0;z<x.n;z++){
       int h=x.hs[z];U& f=avail[h*L+j];f^=b;
       if(!f){
          U& s=idx[h*M+m];s&=~(U(1)<<(j&63));
          if(!s&&m==first[h])while(first[h]<M&&!idx[h*M+first[h]])++first[h];
       }
    }
 }
 vector<X> bins(B,{0,0});int miss=0;
 for(int y=0;y<(int)K.size();y++){
    int p=pos[y];if(p<0){miss++;continue;}
    const X x=v[K[y].id].x;if(p>=B||hit(bins[p],x))abort();
    bins[p]=un(bins[p],x);
 }
 if(miss!=bad)abort();
 if(bad)failed++;else checked++;
 return bad;
}
extern "C" void init(int N,int nh,const U* a,const U* b,const int* t,int q,int budget){
 B=budget;H=nh;L=(B+63)/64;M=(L+63)/64;lm=(B&63)?((U(1)<<(B&63))-1):~U(0);
 checked=simple=failed=0;v.resize(N);live.clear();
 for(int i=0;i<N;i++){
   V& x=v[i];x={{a[i],b[i]},0,{},mix(a[i]^mix(b[i]))};
   for(int p=0;p<2;p++)for(U s=p?b[i]:a[i];s;s&=s-1)x.hs[x.n++]=64*p+__builtin_ctzll(s);
   if(t[i]>=q)live.push_back(i);
 }
}
extern "C" int root(){return pack(live,2,true);}
extern "C" int peel(U a,U b,U c,U d,int retry){
 X K{a,b},F{c,d},used{};int n=0;
 for(int i:live)if(sub(v[i].x,K)){n++;used=un(used,v[i].x);}
 if(!n)return 0;
 vector<int> Q;Q.reserve(live.size());
 for(int i:live)if(hit(used,v[i].x))Q.push_back(i);
 if(pack(Q,0,false)&&(!retry||pack(Q,2,false)))return -1;
 int old=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
   return sub(v[i].x,K)||sub(v[i].x,F);
 }),live.end());
 return old-live.size();
}
extern "C" void stats(int* s){s[0]=live.size();s[1]=checked;s[2]=simple;s[3]=failed;}
'''
def run(lib,q,end):
    B=sum(v for t,v in S.items() if t>=q)
    lib.init(N,len(ch),aa,bb,tt,q,B)
    stats=(J*4)()
    print("START k14 tail",q,"bound",B,flush=True)
    # Try full two-tip palettes immediately, not their short-span subsets.
    # Record successful groups as a bitmap over reflection representatives,
    # permitting the exact same residual to be rebuilt in a later run.
    for p,span in [(1,k-2),(1,k),(2,k-2),(2,k),(3,5),(3,8),(3,k-2),(3,k)]:
        s=time.monotonic()
        if s>end-3:break
        reps=[tips for tips in combinations(range(1,k-1),p)
              if tips<=tuple(k-1-u for u in reversed(tips))]
        won=fail=removed=done=0
        for j,tips in enumerate(reps):
            if time.monotonic()>end-3:break
            K,F=palette(tips,span)
            r=lib.peel(U(K&lo),U(K>>64),U(F&lo),U(F>>64),int(p<=2))
            if r>0:won|=1<<j;removed+=r
            if r<0:fail|=1<<j
            done+=1
        lib.stats(stats)
        print(q,(p,span),"attempted",done,"win/fail bitmap",hex(won),hex(fail),
              "removed",removed,"live/replayed/simple/failed",list(stats),
              "s",round(time.monotonic()-s,2),flush=True)
        if p>=2:
            bad=lib.root()
            print(q,"residual incompletely packed",bad,flush=True)
            if not bad:
                print("EXACT k14 tail",q,"maximum",B,flush=True)
                return True
    print("NOT CERTIFIED k14 tail",q,flush=True)
    return False

end=time.monotonic()+268
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"unit.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    for q in (1,3,2):
        if time.monotonic()>end-7:break
        run(lib,q,min(end,time.monotonic()+(189 if q==1 else 54)))
```
