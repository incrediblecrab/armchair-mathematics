```python
from functools import cache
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
A=[a for a in R if a.bit_count()>1]
assert len(A)==742887
assert all(sum(bool(a&cb[i,i+2]) for a in R)==208012 for i in range(12))
assert {a for a in R if a.bit_count()==1}=={cb[i,i+2] for i in range(12)}
del R
gen.cache_clear()
N=len(A); U=ct.c_uint64; J=ct.c_int; lo=(1<<64)-1
aa=(U*N)(*(a&lo for a in A));bb=(U*N)(*(a>>64 for a in A))
del A
rev=[cb[k-1-j,k-1-i] for i,j in ch]
@cache
def palettes(p,span):
    out=[]
    for tips in combinations(range(1,k-1),p):
        if tips>tuple(k-1-u for u in reversed(tips)):continue
        hs=[h for h,(i,j) in enumerate(ch) if j-i<=span and any(i<u<j for u in tips)]
        a=sum(1<<h for h in hs);f=sum(rev[h] for h in hs)
        out.append((U(a&lo),U(a>>64),U(f&lo),U(f>>64)))
    return out

cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std;using U=uint64_t;
struct X{U a,b;};
static X un(X x,X y){return{x.a|y.a,x.b|y.b};}
static bool hit(X x,X y){return(x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return!(x.a&~y.a)&&!(x.b&~y.b);}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
static U seed=0x517cc1b727220a95ULL;
static int pick(int n){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
 return (uint64_t(uint32_t(seed>>16))*uint32_t(n))>>32;}
struct V{X x;int n;unsigned char hs[14];U hash;};
struct Key{int hot,n,id;long long sq;U hash;};
static vector<V> v;
static vector<int> live,head,linkv,pos,stamp,first,fc;
static vector<U> av,ix;
static int B,H,L,M,checked,simple,repaired,firstbad,clockid=20;
static U lm;
static void place(int i,int p){
 int j=p>>6,m=j>>6;U b=U(1)<<(p&63),jb=U(1)<<(j&63);
 for(int z=0;z<v[i].n;z++){
   int h=v[i].hs[z];U& f=av[h*L+j];if(!(f&b))abort();f^=b;fc[h]--;
   if(!f){U& s=ix[h*M+m];s&=~jb;
      if(!s&&m==first[h])while(first[h]<M&&!ix[h*M+first[h]])++first[h];}
 }
 pos[i]=p;linkv[i]=head[p];head[p]=i;
}
static void erasev(int i,int p){
 int j=p>>6,m=j>>6;U b=U(1)<<(p&63),jb=U(1)<<(j&63);
 for(int z=0;z<v[i].n;z++){
   int h=v[i].hs[z];av[h*L+j]|=b;ix[h*M+m]|=jb;first[h]=min(first[h],m);fc[h]++;
 }
 int* f=&head[p];while(*f!=i){if(*f<0)abort();f=&linkv[*f];}*f=linkv[i];pos[i]=-1;
}
static int direct(int i){
 const V& x=v[i];int base=0,h0=x.hs[0];
 for(int z=0;z<x.n;z++){int h=x.hs[z];base=max(base,first[h]);if(fc[h]<fc[h0])h0=h;}
 for(int m=base;m<M;m++){
   U sel=ix[h0*M+m];
   for(int z=0;z<x.n&&sel;z++)sel&=ix[x.hs[z]*M+m];
   for(;sel;sel&=sel-1){
     int j=64*m+__builtin_ctzll(sel);U f=av[h0*L+j];
     for(int z=0;z<x.n&&f;z++)f&=av[x.hs[z]*L+j];
     if(f)return 64*j+__builtin_ctzll(f);
   }
 }
 return -1;
}
static int hole(int h){
 int n=M-first[h];if(!n)return -1;
 int m=first[h]+pick(n);while(!ix[h*M+m]){if(++m==M)m=first[h];}
 auto bit=[](U x){U a=x&(~U(0)<<pick(64));return __builtin_ctzll(a?a:x);};
 int j=64*m+bit(ix[h*M+m]);return 64*j+bit(av[h*L+j]);
}
static int pack(const vector<int>& P,int mode,double sec){
 if((int)P.size()<=B){simple++;firstbad=0;return 0;}
 array<int,128> load{};
 for(int i:P)for(int z=0;z<v[i].n;z++)load[v[i].hs[z]]++;
 vector<Key> K;K.reserve(P.size());
 for(int i:P){
   const V& x=v[i];int hot=0;long long sq=0;
   for(int z=0;z<x.n;z++){int d=load[x.hs[z]];hot+=(100LL*d>=94LL*B);sq+=1LL*d*d;}
   K.push_back({hot,x.n,i,sq,x.hash});
 }
 sort(K.begin(),K.end(),[&](const Key& x,const Key& y){
   if(mode==2&&x.n!=y.n)return x.n>y.n;
   if(x.hot!=y.hot)return x.hot>y.hot;
   if(x.sq!=y.sq)return x.sq>y.sq;return x.hash<y.hash;
 });
 av.assign(size_t(H)*L,~U(0));ix.assign(size_t(H)*M,~U(0));
 first.assign(H,0);fc.assign(H,B);head.assign(B,-1);
 for(int h=0;h<H;h++){av[h*L+L-1]=lm;if(L&63)ix[h*M+M-1]=(U(1)<<(L&63))-1;}
 vector<int> pid(H*H,-1),pf;vector<U> pix;vector<int> missing;
 for(const Key& key:K){
    int i=key.id;const V& x=v[i];pos[i]=-1;
    int u=x.hs[0],w=x.hs[1];if(load[u]<load[w])swap(u,w);
    int base=max(first[u],first[w]);
    for(int z=2;z<x.n;z++){
       int h=x.hs[z];base=max(base,first[h]);
       if(load[h]>load[w]){w=h;if(load[u]<load[w])swap(u,w);}
    }
    int pair=min(u,w)*H+max(u,w),id=pid[pair];
    if(id<0){id=pid[pair]=pf.size();pf.push_back(0);pix.resize(size_t(id+1)*M,~U(0));}
    base=max(base,pf[id]);int p=-1;
    for(int m=base;m<M&&p<0;m++){
       U& allowed=pix[id*M+m];U s=allowed&ix[u*M+m]&ix[w*M+m];
       for(int z=0;z<x.n&&s;z++)s&=ix[x.hs[z]*M+m];
       for(;s;s&=s-1){
         int j=64*m+__builtin_ctzll(s);U f=av[u*L+j]&av[w*L+j];
         if(!f){allowed&=~(U(1)<<(j&63));continue;}
         for(int z=0;z<x.n&&f;z++)f&=av[x.hs[z]*L+j];
         if(f){p=64*j+__builtin_ctzll(f);break;}
       }
       if(m==pf[id] && !(allowed&ix[u*M+m]&ix[w*M+m]))++pf[id];
    }
    if(p<0)missing.push_back(i);else place(i,p);
 }
 firstbad=missing.size();
 auto end=chrono::steady_clock::now()+chrono::milliseconds((int)(sec*1000));
 for(int round=0;!missing.empty()&&chrono::steady_clock::now()<end;round++){
    for(int j=missing.size()-1;j>0;j--)swap(missing[j],missing[pick(j+1)]);
    int n=0;
    for(int i:missing){
       if(chrono::steady_clock::now()<end)for(int it=0;it<min(60,12+round*4);it++){
          int p=direct(i);if(p>=0){place(i,p);i=-1;break;}
          const V& x=v[i];int h=x.hs[0];
          for(int z=1;z<x.n;z++)if(fc[x.hs[z]]<fc[h])h=x.hs[z];
          int best=-1,bp=-1;double score=-1;++clockid;
          for(int z=0;z<40;z++){
             int p=z<25?hole(h):-1;if(p<0)p=pick(B);
             int y=-1;for(int a=head[p];a>=0;a=linkv[a])if(hit(x.x,v[a].x)){
                if(y>=0){y=-2;break;}y=a;
             }
             if(y==-1){place(i,p);i=-1;break;}
             if(y<0||clockid-stamp[y]<=8)continue;
             int slack=B;for(int j=0;j<v[y].n;j++)slack=min(slack,fc[v[y].hs[j]]);
             double sc=(double)(1+slack)/(1+v[y].n)*(1+pick(32));
             if(sc>score){score=sc;best=y;bp=p;}
          }
          if(i<0||best<0)break;
          erasev(best,bp);place(i,bp);stamp[i]=clockid;i=best;
       }
       if(i>=0)missing[n++]=i;
    }
    missing.resize(n);
 }
 if(!missing.empty())return missing.size();
 vector<X> bins(B,{0,0});
 for(int i:P){int p=pos[i];if(p<0||p>=B||hit(bins[p],v[i].x))abort();bins[p]=un(bins[p],v[i].x);}
 checked++;repaired+=(firstbad!=0);return 0;
}
static int removegrp(X K,X F){
 int n=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
   return sub(v[i].x,K)||sub(v[i].x,F);}),live.end());
 return n-live.size();
}
extern "C" int prune(U a,U b,U c,U d){return removegrp({a,b},{c,d});}
extern "C" void init(int N,int nh,const U* a,const U* b,int budget){
 B=budget;H=nh;L=(B+63)/64;M=(L+63)/64;lm=(B&63)?((U(1)<<(B&63))-1):~U(0);
 v.resize(N);pos.resize(N);linkv.resize(N);stamp.assign(N,0);
 for(int i=0;i<N;i++){
   V& x=v[i];x={{a[i],b[i]},0,{},mix(a[i]^mix(b[i]))};
   for(int p=0;p<2;p++)for(U s=p?b[i]:a[i];s;s&=s-1)x.hs[x.n++]=64*p+__builtin_ctzll(s);
   live.push_back(i);
 }
}
extern "C" int root(double sec){return pack(live,2,sec);}
extern "C" int peel(U a,U b,U c,U d,double sec){
 X K{a,b},F{c,d},used{};int n=0;
 for(int i:live)if(sub(v[i].x,K)){n++;used=un(used,v[i].x);}
 if(!n)return 0;
 vector<int> Q;Q.reserve(live.size());for(int i:live)if(hit(used,v[i].x))Q.push_back(i);
 if(pack(Q,0,sec))return -1;
 return removegrp(K,F);
}
extern "C" void stats(int* s){
 s[0]=live.size();s[1]=checked;s[2]=simple;s[3]=repaired;s[4]=firstbad;
}
'''
prior=[(1,12,0x3f),(1,14,0x3e),(2,12,0x21020170e),(2,14,0x201607),
       (2,7,0x4e7cfe0f0),(2,10,0x44fe0f0),(2,12,0x82090),(2,14,0x210080108),
       (3,5,0x18016efbf7f7f800)]
end=time.monotonic()+269
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"continue.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so);lib.init(N,len(ch),aa,bb,208012)
    for p,s,bits in prior:
        for j,args in enumerate(palettes(p,s)):
            if bits>>j&1:assert lib.prune(*args)>0
    st=(J*5)();lib.stats(st)
    assert st[0]==684320
    print("k14 n15 resumed verified residual",st[0],flush=True)
    solved=False
    for p,s,begin in [(3,5,61),(3,7,0),(2,12,0),(3,9,0),(3,12,0),(4,5,0)]:
        if time.monotonic()>end-8:break
        start=time.monotonic();wins=fail=removed=0;stop=begin
        for j,args in enumerate(palettes(p,s)):
            if j<begin:continue
            if time.monotonic()>end-9:break
            r=lib.peel(*args,ct.c_double(.35 if p==3 else .65))
            if r>0:wins|=1<<j;removed+=r
            if r<0:fail|=1<<j
            stop=j+1
        lib.stats(st)
        print((p,s),"range",begin,stop,"win/fail",hex(wins),hex(fail),
              "removed",removed,"live/replayed/simple/repair-wins/last-firstbad",list(st),
              "sec",round(time.monotonic()-start,2),flush=True)
        repair=max(.2,min(10,end-time.monotonic()-4))
        bad=lib.root(ct.c_double(repair));lib.stats(st)
        print("root missing before/after",st[4],bad,"residual",st[0],flush=True)
        if not bad:
            solved=True;break
    print("EXACT k14 n15 maximum 208012; all twelve unit upper tails now certified"
          if solved else "k14 n15 still unresolved; partial bins are not a clique",flush=True)
```
