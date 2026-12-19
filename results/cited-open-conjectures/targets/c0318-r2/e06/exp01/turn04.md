```python
from functools import cache
from collections import Counter
from math import comb
import ctypes as ct
import os, shutil, tempfile, subprocess, time

def C(r):
    return comb(2*r,r)//(r+1)

def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a-=b

def setup(k):
    ch=[(i,j) for i in range(k) for j in range(i+2,k)]
    cb={c:1<<i for i,c in enumerate(ch)}
    @cache
    def gen(i,j):
        if j-i<=1: return (0,)
        return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                     for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
    R=gen(0,k)
    assert len(set(R))==len(R)==C(k-1)
    t=lambda a:k-1-a.bit_count()
    S=Counter(t(a) for a in R if a&cb[0,2])
    E=sum(cb[i,i+2] for i in range(k-2))
    assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(k-2)}
    for h in bits(E):
        assert Counter(t(a) for a in R if a&(1<<h))==S
    hist=Counter(map(t,R))
    for m in {1,2,3,4,5,15,32}:
        for j in hist:
            assert W(m,j)==sum((-1)**b*comb(j-b,b)*C(m+j-1-b) for b in range(j//2+1))
        assert sum(d*W(m,j) for j,d in hist.items())==C(m+k-2)
        assert sum(d*W(m,j) for j,d in S.items())==C(m+k-3)
    A=[a for a in R if a.bit_count()>=2]
    gen.cache_clear()
    return ch,A,[t(a) for a in A],S

cpp=r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <vector>
#include <array>
using namespace std;
using U=uint64_t;
using Cl=chrono::steady_clock;
struct V { U a,b; int w,t,hs[18],n; };
static vector<V> v;
static int H,*out,olen;
static vector<int> path;
static Cl::time_point endt;
static long long st[8];
static bool hit(U a,U b,const V& y){return (a&y.a)||(b&y.b);}
struct Key {long long a,b,c; U d; int id;};
static U hashv(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
// A placement marks precisely the occupied chord/bin pairs. The auxiliary
// index only skips words already completely occupied for some required chord.
static int pack(const vector<int>& P,int B,int mode,vector<int>& bad) {
 ++st[0]; st[1]+=P.size();
 if(Cl::now()>endt)return -1;
 long long sum=0;
 array<int,128> load{};
 for(int i:P){const V& x=v[i];sum+=x.w;for(int z=0;z<x.n;z++)load[x.hs[z]]+=x.w;}
 if(sum<=B)return 0;
 int L=(B+63)/64,M=(L+63)/64;
 vector<U> use(size_t(H)*L),notfull(size_t(H)*M,~U(0));
 const U lm=(B%64)?((U(1)<<(B%64))-1):~U(0);
 if(L%64) for(int h=0;h<H;h++)notfull[h*M+M-1]=(U(1)<<(L%64))-1;
 vector<int> start(H);
 vector<Key> order; order.reserve(P.size());
 for(int i:P){
   const V& x=v[i];
   long long hot=0,s=0,ss=0;
   for(int z=0;z<x.n;z++){
      int f=load[x.hs[z]]; hot+=(100LL*f>=94LL*B);s+=f;
      ss+=(long long)f*f;
   }
   long long a=0,b=0,c=0;
   switch(mode){
     case 0:a=hot;b=ss;c=s;break;
     case 1:a=hot;b=x.n;c=ss;break;
     case 2:a=x.n;b=hot;c=ss;break;
     case 3:a=ss;b=s;c=hot;break;
     case 4:a=hot;b=-x.n;c=ss;break;
     case 5:a=hot;b=s;c=x.n;break;
     case 6:a=hot;b=ss/(x.n+1);c=s;break;
     default:a=s;b=ss;c=x.n;break;
   }
   order.push_back({a,b,c,hashv(x.a^hashv(x.b)),i});
 }
 sort(order.begin(),order.end(),[](const Key& x,const Key& y){
    if(x.a!=y.a)return x.a>y.a;if(x.b!=y.b)return x.b>y.b;
    if(x.c!=y.c)return x.c>y.c;return x.d<y.d;
 });
 int p=0;
 for(const Key& key:order){
   if((++p&1023)==0 && Cl::now()>endt)return -1;
   int i=key.id;const V& x=v[i];int left=x.w,base=0;
   for(int z=0;z<x.n;z++)base=max(base,start[x.hs[z]]);
   for(int m=base;m<M && left;m++){
     U sel=~U(0);
     for(int z=0;z<x.n && sel;z++)sel&=notfull[x.hs[z]*M+m];
     for(;sel && left;sel&=sel-1){
       int j=64*m+__builtin_ctzll(sel);
       U f=(j+1==L)?lm:~U(0);
       for(int z=0;z<x.n && f;z++)f&=~use[x.hs[z]*L+j];
       if(!f)continue;
       int cnt=__builtin_popcountll(f);
       if(cnt>left){U r=f;for(int z=0;z<left;z++)r&=r-1;f^=r;cnt=left;}
       for(int z=0;z<x.n;z++){
         int h=x.hs[z];U& u=use[h*L+j];u|=f;
         if(u==((j+1==L)?lm:~U(0))){
            U& a=notfull[h*M+m];a&=~(U(1)<<(j%64));
            if(!a && m==start[h])while(start[h]<M && !notfull[h*M+start[h]])++start[h];
         }
       }
       left-=cnt;
     }
   }
   if(left)bad.push_back(i);
 }
 return 0;
}
static int solve(const vector<int>& P,int B,int root,int chosenmode){
 ++st[2];
 if(Cl::now()>endt)return -1;
 if(B<0){olen=path.size();copy(path.begin(),path.end(),out);return 1;}
 vector<int> bad;
 if(pack(P,B,chosenmode,bad)<0)return -1;
 if(root){st[3]=bad.size();}
 if(bad.empty())return 0;
 if(root){
   // Put close masks together so one union-of-neighborhoods test can
   // eliminate several deferred anchors at once.
   sort(bad.begin(),bad.end(),[](int i,int j){
      const V &x=v[i],&y=v[j];return x.b!=y.b?x.b<y.b:x.a<y.a;
   });
 }
 vector<char> gone(v.size(),0);
 auto batch=[&](auto&& self,int l,int r)->int{
    if(Cl::now()>endt)return -1;
    U a=0,b=0;for(int z=l;z<r;z++){a|=v[bad[z]].a;b|=v[bad[z]].b;}
    vector<int> Q;
    for(int j:P)if(!gone[j]&&hit(a,b,v[j]))Q.push_back(j);
    if(r-l>1){
       vector<int> fails;
       if(pack(Q,B,0,fails)<0)return -1;
       if(fails.empty()){st[4]++;st[5]+=r-l;}
       else {
          int m=(l+r)/2;
          int s=self(self,l,m);if(s)return s;
          return self(self,m,r);
       }
    }else{
       int i=bad[l];
       Q.erase(remove(Q.begin(),Q.end(),i),Q.end());
       path.push_back(i);int s=solve(Q,B-v[i].w,0,0);path.pop_back();if(s)return s;
    }
    for(int z=l;z<r;z++)gone[bad[z]]=1;
    return 0;
 };
 int block=root?16:1;
 for(int l=0;l<(int)bad.size();l+=block){
    int s=batch(batch,l,min(l+block,(int)bad.size()));if(s)return s;
 }
 return 0;
}
extern "C" int run(int N,int nh,const U* a,const U* b,const int* w,const int* t,
 int B,int mode,int probe,double sec,int* ans,long long* stats){
 H=nh;v.resize(N);out=ans;olen=0;path.clear();fill(st,st+8,0);
 endt=Cl::now()+chrono::milliseconds((int)(sec*1000));
 vector<int>P;
 for(int i=0;i<N;i++){V& x=v[i];x={a[i],b[i],w[i],t[i],{},0};
   for(U u=x.a;u;u&=u-1)x.hs[x.n++]=__builtin_ctzll(u);
   for(U u=x.b;u;u&=u-1)x.hs[x.n++]=64+__builtin_ctzll(u);
   if(w[i])P.push_back(i);
 }
 int s;
 if(probe){vector<int>bad;s=pack(P,B,mode,bad);st[3]=bad.size();}
 else s=solve(P,B,1,mode);
 st[6]=olen;copy(st,st+8,stats);return s;
}
'''
def test(lib,k,deadline):
    ch,A,ts,S=setup(k)
    N=len(A); U=ct.c_uint64; J=ct.c_int
    aa=(U*N)(*(a&((1<<64)-1) for a in A));bb=(U*N)(*(a>>64 for a in A))
    tt=(J*N)(*ts); ans=(J*N)(); stats=(ct.c_longlong*8)()
    m0=15-k
    print("k",k,"nonsingleton",N,flush=True)
    jobs=[("n15",1)]+[("base-tail",q) for q in ([2,3] if k==12 else [2,3,4])]
    for tag,q in jobs:
        s=time.monotonic()
        if deadline-s<2:break
        d={t:W(m0,t)*int(t>=q) for t in S}
        bound=sum(S[t]*d[t] for t in S)
        w=(J*N)(*(d[t] for t in ts))
        modes=[]
        for mode in [0,1,2,3,4,5,6,7]:
            if time.monotonic()>deadline-1:break
            r=lib.run(N,len(ch),aa,bb,w,tt,bound,mode,1,ct.c_double(min(12,deadline-time.monotonic())),ans,stats)
            if r==0:modes.append((stats[3],mode))
            if r==0 and stats[3]==0:break
        print(tag,q,"probe (unpacked,mode)",modes,flush=True)
        if not modes or time.monotonic()>deadline-1:break
        cap=min(deadline-time.monotonic(),(55 if k==12 else 85) if q==1 else 40)
        r=lib.run(N,len(ch),aa,bb,w,tt,bound,min(modes)[1],0,ct.c_double(cap),ans,stats)
        print(k,tag,q,{-1:"TIMEOUT",0:"EXACT",1:"EXCESS"}[r],"bound",bound,
              "packs,placements,nodes,rootbad,groups,grouped",list(stats)[:6],
              "s",round(time.monotonic()-s,3),flush=True)
        if r==1:
            I=list(ans[:stats[6]])
            assert all(A[i]&A[j] for pos,i in enumerate(I) for j in I[:pos])
            hh=Counter(ts[i] for i in I)
            assert sum(hh[t]*d[t] for t in hh)>bound
            for n in list(range(15,401))+[k+2**j for j in range(9,17)]:
                val=sum(d0*W(n-k,t) for t,d0 in hh.items())
                if val>C(n-3):
                    print("COUNTEREXAMPLE k,n,size,star",k,n,val,C(n-3),
                          [[ch[h] for h in bits(A[i])] for i in I],flush=True)
                    return True
    return False

end=time.monotonic()+274
with tempfile.TemporaryDirectory() as td:
    so=os.path.join(td,"pack.so")
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-std=c++17","-O3","-shared","-fPIC","-","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    if not test(lib,12,min(end,time.monotonic()+133)) and time.monotonic()<end-5:
        test(lib,13,end)
```
