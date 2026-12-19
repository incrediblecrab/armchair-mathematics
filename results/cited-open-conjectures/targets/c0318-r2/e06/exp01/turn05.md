```python
from functools import cache
from math import comb
from collections import Counter
import ctypes as ct
import shutil, subprocess, tempfile, time
from pathlib import Path

def C(j):
    return comb(2*j,j)//(j+1)

def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

def setup(k):
    ch=[(i,j) for i in range(k) for j in range(i+2,k)]
    cb={e:1<<h for h,e in enumerate(ch)}
    @cache
    def gen(i,j):
        if j-i<2: return (0,)
        return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                     for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
    R=gen(0,k)
    assert len(set(R))==len(R)==C(k-1)
    t=lambda a:k-1-a.bit_count()
    S=Counter(t(a) for a in R if a&cb[0,2])
    for i in range(k-2):
        assert Counter(t(a) for a in R if a&cb[i,i+2])==S
    E=sum(cb[i,i+2] for i in range(k-2))
    assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(k-2)}
    for m in {1,2,3,4,8,15,32}:
        vals={j:W(m,j) for j in range(1,k)}
        assert all(w==sum((-1)**b*comb(j-b,b)*C(m+j-1-b) for b in range(j//2+1))
                   for j,w in vals.items())
        assert sum(vals[t(a)] for a in R)==C(k+m-2)
        assert sum(vals[j]*v for j,v in S.items())==C(k+m-3)
    A=[a for a in R if a.bit_count()>1]
    assert all(a&E for a in A)
    gen.cache_clear()
    return ch,A,[t(a) for a in A],S

cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
struct Mask {U a,b;};
struct V {Mask x; int n,w,hs[18];};
static vector<V> v;
static vector<int> live;
static int H,B;
static bool meets(Mask x,Mask y){return (x.a&y.a)||(x.b&y.b);}
static bool sub(Mask x,Mask y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static U hashv(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct Key{int hot,n;long long sq; U h;int i;};
// Return the number of incompletely packed traces. No rounding of demands.
static int pack(const vector<int>& P,int mode){
 array<int,128> load{}; long long sum=0;
 for(int i:P){const V& x=v[i];sum+=x.w;for(int z=0;z<x.n;z++)load[x.hs[z]]+=x.w;}
 if(sum<=B)return 0;
 int L=(B+63)/64,M=(L+63)/64;
 vector<U> use(size_t(H)*L),nf(size_t(H)*M,~U(0));
 U lm=(B%64)?((U(1)<<(B%64))-1):~U(0);
 if(L%64)for(int h=0;h<H;h++)nf[h*M+M-1]=(U(1)<<(L%64))-1;
 vector<int> start(H);
 vector<Key> order;order.reserve(P.size());
 for(int i:P){
    const V& x=v[i];int hot=0;long long sq=0;
    for(int z=0;z<x.n;z++){int d=load[x.hs[z]];hot+=(100LL*d>=94LL*B);sq+=1LL*d*d;}
    order.push_back({hot,x.n,sq,hashv(x.x.a^hashv(x.x.b)),i});
 }
 sort(order.begin(),order.end(),[mode](const Key& x,const Key& y){
    if(mode==2 && x.n!=y.n)return x.n>y.n;
    if(x.hot!=y.hot)return x.hot>y.hot;
    if(mode==1 && x.n!=y.n)return x.n>y.n;
    if(x.sq!=y.sq)return x.sq>y.sq;
    return x.h<y.h;
 });
 int bad=0;
 for(const Key& key:order){
   const V& x=v[key.i];int left=x.w,base=0;
   for(int z=0;z<x.n;z++)base=max(base,start[x.hs[z]]);
   for(int m=base;m<M && left;m++){
     U sel=~U(0);for(int z=0;z<x.n && sel;z++)sel&=nf[x.hs[z]*M+m];
     for(;sel && left;sel&=sel-1){
       int j=64*m+__builtin_ctzll(sel);U mask=(j+1==L)?lm:~U(0),f=mask;
       for(int z=0;z<x.n && f;z++)f&=~use[x.hs[z]*L+j];
       if(!f)continue;
       int cnt=__builtin_popcountll(f);
       if(cnt>left){U r=f;for(int z=0;z<left;z++)r&=r-1;f^=r;cnt=left;}
       for(int z=0;z<x.n;z++){
          int h=x.hs[z];U& u=use[h*L+j];u|=f;
          if(u==mask){U& s=nf[h*M+m];s&=~(U(1)<<(j%64));
             if(!s && m==start[h])while(start[h]<M && !nf[h*M+start[h]])++start[h];}
       }
       left-=cnt;
     }
   }
   bad+=(left!=0);
 }
 return bad;
}
extern "C" void init(int N,int nh,const U* a,const U* b,const int* w,int bound){
 H=nh;B=bound;v.resize(N);live.clear();
 for(int i=0;i<N;i++){V& x=v[i];x={{a[i],b[i]},0,w[i],{}};
   for(U u=a[i];u;u&=u-1)x.hs[x.n++]=__builtin_ctzll(u);
   for(U u=b[i];u;u&=u-1)x.hs[x.n++]=64+__builtin_ctzll(u);
   if(w[i])live.push_back(i);
 }
}
extern "C" int root(){return pack(live,2);}
extern "C" int countlive(){return live.size();}
// live is reflection-invariant at entry and exit. A clique using a trace
// contained in K is wholly in the meeting pool of K (also its anchor).
extern "C" int peel(U a,U b,U c,U d,int retry){
 Mask K{a,b},F{c,d};int count=0;Mask actual{};
 for(int i:live)if(sub(v[i].x,K)){
   ++count;actual.a|=v[i].x.a;actual.b|=v[i].x.b;
 }
 if(!count)return 0;
 vector<int> Q;
 for(int i:live)if(meets(v[i].x,actual))Q.push_back(i);
 if(pack(Q,0) && (!retry || pack(Q,2)))return -1;
 int n=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
     return sub(v[i].x,K)||sub(v[i].x,F);}),live.end());
 return n-live.size();
}
'''
def experiment(lib,k,end):
    from itertools import combinations
    ch,A,ts,S=setup(k)
    N=len(A); U=ct.c_uint64; J=ct.c_int; lo=(1<<64)-1
    aa=(U*N)(*(a&lo for a in A));bb=(U*N)(*(a>>64 for a in A))
    cb={e:1<<h for h,e in enumerate(ch)}
    rev=[cb[k-1-j,k-1-i] for i,j in ch]
    def palette(tips,L):
        hs=[h for h,(i,j) in enumerate(ch)
            if j-i<=L and any(i<u<j for u in tips)]
        return sum(1<<h for h in hs),sum(rev[h] for h in hs)
    qs=[1,2] if k==12 else [1,2,3,4]
    for q in qs:
        if time.monotonic()>end-2:break
        d={t:W(15-k,t)*int(t>=q) for t in S}
        B=sum(S[t]*w for t,w in d.items())
        assert q!=1 or B==208012
        ww=(J*N)(*(d[t] for t in ts))
        lib.init(N,len(ch),aa,bb,ww,B)
        print("START",k,q,"bound",B,"active",lib.countlive(),"initial bad",lib.root(),flush=True)
        solved=False
        for p,L in [(1,k),(2,4),(2,6),(2,k),(3,3),(3,5),(3,7),(3,k),
                    (4,3),(4,5),(4,7),(4,k),(5,4),(5,k)]:
            s=time.monotonic();cnt=fail=skip=removed=0
            for tips in combinations(range(1,k-1),p):
                if tips>tuple(k-1-u for u in reversed(tips)):continue
                if time.monotonic()>end-1:break
                a,f=palette(tips,L)
                r=lib.peel(U(a&lo),U(a>>64),U(f&lo),U(f>>64),int(p<=2))
                if r>0: cnt+=1;removed+=r
                elif r<0:fail+=1
                else:skip+=1
            bad=lib.root()
            print(k,q,"tips,span",p,L,"certified/failed/empty",cnt,fail,skip,
                  "removed",removed,"live",lib.countlive(),"rootbad",bad,
                  "sec",round(time.monotonic()-s,2),flush=True)
            if not bad:
                solved=True
                print("EXACT",k,"n15-tail",q,B,flush=True)
                break
            if time.monotonic()>end-1:break
        if not solved:print("NOT CERTIFIED",k,q,flush=True)
        if time.monotonic()>end-2:break

end=time.monotonic()+274
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"peel.so")
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-std=c++17","-O3","-shared","-fPIC","-","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    experiment(lib,12,min(end,time.monotonic()+155))
    if time.monotonic()<end-5:experiment(lib,13,end)
```
