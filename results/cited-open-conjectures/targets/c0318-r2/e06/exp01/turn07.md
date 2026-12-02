```python
from functools import cache
from collections import Counter
from itertools import combinations
from math import comb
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
ears=[cb[i,i+2] for i in range(k-2)]+[cb[0,k-1]]
assert {a for a in R if a.bit_count()==1}==set(ears[:-1])
for e in ears[:-1]:
    assert Counter(k-1-a.bit_count() for a in R if a&e)==S
A=[a for a in R if a.bit_count()>=2]
del R
gen.cache_clear()
N=len(A); U=ct.c_uint64; J=ct.c_int; lo=(1<<64)-1
aa=(U*N)(*(a&lo for a in A));bb=(U*N)(*(a>>64 for a in A))
tt=(J*N)(*(k-1-a.bit_count() for a in A))
eh=(J*len(ears))(*(e.bit_length()-1 for e in ears))
del A
rev=[cb[k-1-j,k-1-i] for i,j in ch]
def palette(tips,span):
    hs=[h for h,(i,j) in enumerate(ch)
        if j-i<=span and any(i<u<j for u in tips)]
    return sum(1<<h for h in hs),sum(rev[h] for h in hs)

# Reoptimize all placements through one ear as a bipartite matching:
# an occupied bin is available to a new row if its old ear-holder
# can move and the rest of the bin is chord-disjoint from the new row.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
struct X{U a,b;};
static X join(X x,X y){return {x.a|y.a,x.b|y.b};}
static X minusx(X x,X y){return {x.a^y.a,x.b^y.b};}
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
static U seed;
static inline int pick(int n){
 seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
 return (uint64_t(uint32_t(seed>>16))*uint32_t(n))>>32;
}
struct V{X x;int t,ears;};
static vector<V> v;
static vector<int> live,base,loc;
static vector<X> binv,ear;
static int B,E,verified,packcalls;
static long long moved,examined;
static void check(const vector<int>& P){
 vector<X> b(B,{0,0});
 for(int i:P){
   int p=loc[i];if(p<0||p>=B||hit(b[p],v[i].x))abort();
   b[p]=join(b[p],v[i].x);
 }
 verified++;
}
static void put(int i,int p){
 if(loc[i]>=0||hit(binv[p],v[i].x))abort();
 binv[p]=join(binv[p],v[i].x);loc[i]=p;
}
static void moveit(int i,int p){
 int old=loc[i];binv[old]=minusx(binv[old],v[i].x);loc[i]=-1;put(i,p);
}
static int pack(const vector<int>& P,bool inherit,int rounds,int intensity,bool save){
 packcalls++;examined+=P.size();
 binv.assign(B,{0,0});
 array<vector<int>,16> rows;
 int bad=0;
 for(int i:P){
    loc[i]=-1;
    if(inherit&&base[i]>=0)put(i,base[i]);else bad++;
    for(int u=v[i].ears;u;u&=u-1)rows[__builtin_ctz(u)].push_back(i);
 }
 vector<int> order(E);iota(order.begin(),order.end(),0);
 sort(order.begin(),order.end(),[&](int a,int b){
   return rows[a].size()!=rows[b].size()?rows[a].size()>rows[b].size():a<b;
 });
 for(int round=0;round<rounds && bad;round++){
   if(round)for(int j=E-1;j>0;j--)swap(order[j],order[pick(j+1)]);
   for(int h:order){
      vector<int> todo,owners,holes;
      for(int i:rows[h])if(loc[i]<0)todo.push_back(i);else owners.push_back(i);
      if(todo.empty())continue;
      holes.reserve(B-owners.size());
      for(int p=0;p<B;p++)if(!hit(binv[p],ear[h]))holes.push_back(p);
      if((int)holes.size()+(int)owners.size()!=B)abort();
      if(round)for(int j=(int)todo.size()-1;j>0;j--)swap(todo[j],todo[pick(j+1)]);
      for(int i:todo){
        if(holes.empty())break;
        const X x=v[i].x;
        int idx=-1,via=-1,via2=-1;
        int n=holes.size(), trials=min(n,24*intensity);
        int start=pick(n);
        for(int z=0;z<trials;z++){
          int j=(trials==n)?(start+z)%n:pick(n);
          if(!hit(x,binv[holes[j]])){idx=j;break;}
        }
        if(idx<0&&!owners.empty()){
          int hh[8],root[12],rootHole[12],nr=0;
          int nf=min(8,n);for(int z=0;z<nf;z++)hh[z]=pick(n);
          for(int z=0;z<48*intensity && idx<0;z++){
            int y=owners[pick(owners.size())],p=loc[y];
            X rest=minusx(binv[p],v[y].x);
            bool xi=!hit(x,rest);
            if(xi||nr<12){
              for(int j=0;j<nf;j++)if(!hit(binv[holes[hh[j]]],v[y].x)){
                 if(xi){idx=hh[j];via=y;}
                 else if(nr<12){root[nr]=y;rootHole[nr++]=hh[j];}
                 break;
              }
            }
            if(xi&&idx<0){
               for(int j=0;j<nr;j++){
                  int a=root[j],b=loc[a];
                  if(a!=y&&!hit(minusx(binv[b],v[a].x),v[y].x)){
                     idx=rootHole[j];via=a;via2=y;break;
                  }
               }
            }
          }
        }
        if(idx>=0){
          int p=holes[idx];holes[idx]=holes.back();holes.pop_back();
          if(via>=0){int old=loc[via];moveit(via,p);p=old;moved++;}
          if(via2>=0){int old=loc[via2];moveit(via2,p);p=old;moved++;}
          put(i,p);owners.push_back(i);bad--;
        }
      }
   }
 }
 if(!bad)check(P);
 if(save)for(int i:P)base[i]=loc[i];
 return bad;
}
extern "C" int init(int N,const U* a,const U* b,const int* t,const int* eh,
 int ne,int budget,int q,int rounds){
 B=budget;E=ne;seed=0x517cc1b727220a95ULL;verified=packcalls=0;moved=examined=0;
 ear.clear();for(int j=0;j<ne;j++){
   int h=eh[j];ear.push_back(h<64?X{U(1)<<h,0}:X{0,U(1)<<(h-64)});
 }
 v.resize(N);loc.resize(N);base.assign(N,-1);live.clear();
 vector<U> key(N);
 for(int i=0;i<N;i++){
   V& x=v[i];x={{a[i],b[i]},t[i],0};
   for(int j=0;j<E;j++)if(hit(x.x,ear[j]))x.ears|=1<<j;
   if(!x.ears)abort();
   if(t[i]>=q){live.push_back(i);key[i]=mix(a[i]^mix(b[i]));}
 }
 sort(live.begin(),live.end(),[&](int i,int j){
   // Place longer traces first within each ear pass, scrambling ties.
   return v[i].t!=v[j].t?v[i].t<v[j].t:key[i]<key[j];
 });
 return pack(live,false,rounds,1,true);
}
extern "C" int repair(int rounds,int intensity){return pack(live,true,rounds,intensity,true);}
extern "C" int peel(U a,U b,U c,U d,int fresh){
 X K{a,b},F{c,d},act{};int cnt=0;
 for(int i:live)if(sub(v[i].x,K)){cnt++;act=join(act,v[i].x);}
 if(!cnt)return 0;
 vector<int> Q;
 for(int i:live)if(hit(act,v[i].x))Q.push_back(i);
 if(pack(Q,true,2,1,false) && (!fresh || pack(Q,false,2,1,false)))return -1;
 int old=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
   return sub(v[i].x,K)||sub(v[i].x,F);
 }),live.end());
 return old-live.size();
}
extern "C" int active(){return live.size();}
extern "C" void stats(long long* x){x[0]=packcalls;x[1]=verified;x[2]=examined;x[3]=moved;}
'''
def test(lib,q,deadline):
    B=sum(n for t,n in S.items() if t>=q)
    s=time.monotonic()
    bad=lib.init(N,aa,bb,tt,eh,len(ears),B,q,2)
    print("q",q,"bound",B,"active",lib.active(),"initial-unpacked",bad,
          "sec",round(time.monotonic()-s,2),flush=True)
    st=(ct.c_longlong*4)()
    for p,span in [(1,k),(2,5),(2,k),(3,4),(3,7),(3,k),(4,5),(4,k)]:
        if not bad or time.monotonic()>=deadline-2:break
        s=time.monotonic();wins=fail=removed=0
        for tips in combinations(range(1,k-1),p):
            if tips>tuple(k-1-u for u in reversed(tips)):continue
            if time.monotonic()>=deadline-2:break
            K,F=palette(tips,span)
            r=lib.peel(U(K&lo),U(K>>64),U(F&lo),U(F>>64),int(p<=2))
            if r>0:wins+=1;removed+=r
            elif r<0:fail+=1
        bad=lib.repair(2,2)
        lib.stats(st)
        print(q,p,span,"groups",wins,"failed",fail,"removed",removed,
              "remaining",lib.active(),"unpacked",bad,"packs/verified/traces/moves",list(st),
              "sec",round(time.monotonic()-s,2),flush=True)
    if not bad:print("EXACT k14 n15 tail",q,"maximum",B,flush=True)
    else:print("UNRESOLVED k14 n15 tail",q,flush=True)
    return not bad

end=time.monotonic()+257
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"match.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-shared","-fPIC","-o",so],input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    for q in [1,2,3,4,5,6,7,8,9,10,11,12]:
        if time.monotonic()>end-3:break
        test(lib,q,min(end,time.monotonic()+({1:99,2:47,3:28,4:21}.get(q,13))))
```
