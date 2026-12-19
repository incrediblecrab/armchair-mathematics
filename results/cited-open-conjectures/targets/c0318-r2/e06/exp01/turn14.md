```python
from math import comb
from itertools import combinations
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time

# At k=15 the first proper exterior is n=16. Its weights are all 1.
# Even when an exact tail does not close, color the unplaced traces
# in *additional* bins and verify the resulting numerical upper bound.
k=15
ch=[(i,j) for i in range(k) for j in range(i+2,k)]
cb={e:1<<h for h,e in enumerate(ch)}
rev=[cb[k-1-j,k-1-i] for i,j in ch]
U=ct.c_uint64
J=ct.c_int
lo=(1<<64)-1

def hist(d,t):
    # Ordered t nonempty chain segments, each carrying a triangulated cap.
    return t*comb(2*d-t,d)//(2*d-t) if 1<=t<=d else 0

def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

def C(i):
    return comb(2*i,i)//(i+1)

S={t:hist(k-2,t) for t in range(1,k-1)}
assert sum(S.values())==C(k-2)==742900
for m in (1,2,3,8,32):
    for t in range(1,k):
        assert W(m,t)==sum((-1)**j*comb(t-j,j)*C(m+t-1-j) for j in range(t//2+1))
    assert sum(hist(k-1,t)*W(m,t) for t in range(1,k))==C(m+k-2)
    assert sum(S[t]*W(m,t) for t in S)==C(m+k-3)
print("k15 finite base n16; exact internal-ear histogram",list(S.values()),flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <vector>
using namespace std; using U=uint64_t;
struct X{U a=0,b=0;};
static X un(X x,X y){return{x.a|y.a,x.b|y.b};}
static bool hit(X x,X y){return(x.a&y.a)||(x.b&y.b);}
static bool sub(X x,X y){return !(x.a&~y.a)&&!(x.b&~y.b);}
static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct V{X x;U key;unsigned char hs[16],n;};
struct Key{int hot,n,id;long long sq;U hash;};
static vector<V> v;
static vector<int> live;
static int B,H,k,checked,simple;
static int pop(X x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
extern "C" int gen(int K,const int* expected,const int* stars){
 k=K;X c[17][17]{};H=0;X ears{};
 for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
   if(H<64)c[i][j].a=U(1)<<H;else c[i][j].b=U(1)<<(H-64);
   if(j==i+2)ears=un(ears,c[i][j]);H++;
 }
 vector<X> g[17][17];
 for(int d=1;d<=k;d++)for(int i=0;i+d<=k;i++){
   int j=i+d;
   if(d==1){g[i][j].push_back({});continue;}
   for(int s=i+1;s<j;s++){
     X add=un(c[i][s],c[s][j]);
     for(X a:g[i][s])for(X b:g[s][j])g[i][j].push_back(un(add,un(a,b)));
   }
 }
 auto &R=g[0][k];
 sort(R.begin(),R.end(),[](X x,X y){return x.b!=y.b?x.b<y.b:x.a<y.a;});
 int hist[17]{},sh[17][17]{};v.reserve(R.size());
 for(int i=0;i<(int)R.size();i++){
   X x=R[i];if(i&&x.a==R[i-1].a&&x.b==R[i-1].b)abort();
   int n=pop(x),t=k-1-n;hist[t]++;
   for(int h=0;h<k-2;h++)if(hit(x,c[h][h+2]))sh[h][t]++;
   if(n==1&&!sub(x,ears))abort();
   if(n<2)continue;
   V y{x,mix(x.a^mix(x.b)),{},0};
   for(int p=0;p<2;p++)for(U s=p?x.b:x.a;s;s&=s-1)y.hs[y.n++]=64*p+__builtin_ctzll(s);
   v.push_back(y);
 }
 for(int t=1;t<k;t++){
    if(hist[t]!=expected[t])abort();
    for(int h=0;h<k-2;h++)if(sh[h][t]!=stars[t])abort();
 }
 return R.size();
}
extern "C" int reset(int q,int budget){
 B=budget;checked=simple=0;live.clear();
 for(int i=0;i<(int)v.size();i++)if(k-1-v[i].n>=q)live.push_back(i);
 return live.size();
}
// First-fit packing with pair-word summaries. For a root certificate,
// retain every unplaced row and pack those rows afresh in new bins.
static int pack(const vector<int>& P,int cap,int mode,vector<int>* missing){
 if((int)P.size()<=cap){simple++;return P.size();}
 int L=(cap+63)/64,M=(L+63)/64;
 U lm=(cap&63)?((U(1)<<(cap&63))-1):~U(0);
 array<int,128> load{};
 for(int i:P)for(int z=0;z<v[i].n;z++)load[v[i].hs[z]]++;
 vector<Key> order;order.reserve(P.size());
 for(int i:P){
   const V& x=v[i];int hot=0;long long sq=0;
   for(int z=0;z<x.n;z++){int d=load[x.hs[z]];hot+=(100LL*d>=94LL*B);sq+=1LL*d*d;}
   order.push_back({hot,x.n,i,sq,x.key});
 }
 sort(order.begin(),order.end(),[&](const Key& x,const Key& y){
   if(mode==2&&x.n!=y.n)return x.n>y.n;
   if(x.hot!=y.hot)return x.hot>y.hot;
   if(x.sq!=y.sq)return x.sq>y.sq;return x.hash<y.hash;
 });
 vector<U> av(size_t(H)*L,~U(0)),ix(size_t(H)*M,~U(0)),pix;
 vector<int> first(H),pid(H*H,-1),pf,pos(order.size(),-1);
 for(int h=0;h<H;h++){av[h*L+L-1]=lm;if(L&63)ix[h*M+M-1]=(U(1)<<(L&63))-1;}
 int most=0,nmiss=0;
 for(int y=0;y<(int)order.size();y++){
    int i=order[y].id;const V& x=v[i];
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
    if(p<0){
       if(!missing)return -1;
       missing->push_back(i);nmiss++;continue;
    }
    pos[y]=p;most=max(most,p+1);
    U b=U(1)<<(p&63);int j=p>>6,m=j>>6;
    for(int z=0;z<x.n;z++){
       int h=x.hs[z];U& f=av[h*L+j];f^=b;
       if(!f){U& s=ix[h*M+m];s&=~(U(1)<<(j&63));
          if(!s&&m==first[h])while(first[h]<M&&!ix[h*M+first[h]])++first[h];}
    }
 }
 vector<X> bins(most);int skipped=0;
 for(int y=0;y<(int)order.size();y++){
    int p=pos[y];if(p<0){skipped++;continue;}
    X x=v[order[y].id].x;if(p>=cap||hit(bins[p],x))abort();bins[p]=un(bins[p],x);
 }
 if(skipped!=nmiss)abort();checked++;return most;
}
extern "C" int root(int* st){
 vector<int> miss;int used=pack(live,B,2,&miss),extra=0;
 st[0]=miss.size();
 if(!miss.empty()){
    if(miss.size()==1)extra=1;
    else{
       vector<int> extra2;
       int cap=max(1,(int)(miss.size()*3/4));
       extra=pack(miss,cap,2,&extra2)+extra2.size();
    }
 }
 st[1]=extra;st[2]=live.size();st[3]=checked;st[4]=simple;
 return max(B,used+extra);
}
extern "C" int peel(U a,U b,U c,U d){
 X K{a,b},F{c,d},used{};int n=0;
 for(int i:live)if(sub(v[i].x,K)){n++;used=un(used,v[i].x);}
 if(!n)return 0;
 vector<int> Q;
 for(int i:live)if(hit(used,v[i].x))Q.push_back(i);
 if(pack(Q,B,0,nullptr)<0)return -1;
 int old=live.size();
 live.erase(remove_if(live.begin(),live.end(),[&](int i){
   return sub(v[i].x,K)||sub(v[i].x,F);}),live.end());
 return old-live.size();
}
'''
def palettes(p,span):
    for tips in combinations(range(1,k-1),p):
        if tips>tuple(k-1-u for u in reversed(tips)):continue
        hs=[h for h,(i,j) in enumerate(ch) if j-i<=span and any(i<u<j for u in tips)]
        a=sum(1<<h for h in hs);f=sum(rev[h] for h in hs)
        yield U(a&lo),U(a>>64),U(f&lo),U(f>>64)

def test(lib,q,deadline):
    B=sum(n for t,n in S.items() if t>=q)
    active=lib.reset(q,B);st=(J*5)()
    start=time.monotonic()
    ub=lib.root(st)
    print("q",q,"star",B,"active",active,"checked root upper",ub,
          "unplaced/extra/live/checked/simple",list(st),"seconds",round(time.monotonic()-start,2),flush=True)
    for p,s in [(1,k-2),(2,k-2),(3,5),(3,7),(2,k),(3,10)]:
        if ub==B or time.monotonic()>=deadline-2:break
        start=time.monotonic();wins=fail=removed=0
        for j,args in enumerate(palettes(p,s)):
            if time.monotonic()>deadline-2:break
            r=lib.peel(*args)
            if r>0:wins|=1<<j;removed+=r
            if r<0:fail|=1<<j
        ub=min(ub,lib.root(st))
        print("q",q,(p,s),"win/fail",hex(wins),hex(fail),"removed",removed,
              "checked upper",ub,"stats",list(st),"s",round(time.monotonic()-start,2),flush=True)
    print("EXACT" if ub==B else "INTERVAL","k15 unit-tail",q,B,ub,flush=True)
    return ub

end=time.monotonic()+267
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"tails15.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so)
    h=(J*k)(*(hist(k-1,t) for t in range(k)));s=(J*k)(*(S.get(t,0) for t in range(k)))
    assert lib.gen(k,h,s)==2674440
    bounds={}
    for q in range(13,0,-1):
        if time.monotonic()>end-12:break
        cap=({1:0,2:0,3:20,4:60,5:62,6:35}.get(q,15))
        bounds[q]=test(lib,q,min(end,time.monotonic()+cap))
    if len(bounds)==13:
        for tag in [16,17,20,50,"limit"]:
            w=[0]+[(t+1)*2**t if tag=="limit" else W(tag-k,t) for t in range(1,k-1)]
            lower=sum(S[t]*w[t] for t in S)
            upper=sum((w[q]-w[q-1])*bounds[q] for q in bounds)
            assert lower<=upper
            print("k15",tag,"certified lower, upper",lower,upper,flush=True)
```
