```python
from math import comb
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time

# For a hot chord e, split a candidate pool into its e-star S and outsiders.
# Order outsiders x by decreasing d(x)=|S intersect N(x)|. Pack them into
# chord-disjoint bins. If the r-th bin opens at d, a clique using r bins
# has at most r+d members: one selected outsider has at most d neighbors
# in S. This bounds a near-star pool without packing the overloaded star.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;using Set=vector<U>;
struct X{U a=0,b=0;};
static X un(X x,X y){return{x.a|y.a,x.b|y.b};}
static bool hit(X x,X y){return (x.a&y.a)||(x.b&y.b);}
static int pc(X x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
struct V{X x;int n=0,h[15]{},ear=0;};
static vector<V> v;
static vector<X> chords;
static vector<Set> inc;
static vector<U> cachehood;
static vector<int> tag;
static int N,L,H,B,slots,rootleft;
static long long calls,cuts,envwins,peels;
static auto until=chrono::steady_clock::now();
static int sz(const Set& x){int n=0;for(U u:x)n+=__builtin_popcountll(u);return n;}
static void drop(Set& x,int i){x[i>>6]&=~(U(1)<<(i&63));}
static bool has(const Set& x,int i){return (x[i>>6]>>(i&63))&1;}
static const U* hood(int i){
 int s=i%slots;U* out=&cachehood[size_t(s)*L];
 if(tag[s]==i)return out;
 tag[s]=i;copy(inc[v[i].h[0]].begin(),inc[v[i].h[0]].end(),out);
 for(int z=1;z<v[i].n;z++){
   const U* t=inc[v[i].h[z]].data();for(int j=0;j<L;j++)out[j]|=t[j];
 }
 return out;
}
static int count(const Set& x,const U* y){
 int n=0;for(int j=0;j<L;j++)n+=__builtin_popcountll(x[j]&y[j]);return n;
}
struct Key{int d,n,id;};
static bool envelope(vector<Key>& a,int& u){
 sort(a.begin(),a.end(),[](Key x,Key y){
   if(x.d!=y.d)return x.d>y.d;if(x.n!=y.n)return x.n>y.n;return x.id<y.id;
 });
 // Even distinct bins for every outsider sometimes suffice.
 u=-1;for(int j=0;j<(int)a.size();j++)if(j+1+a[j].d>B){u=a[j].d;break;}
 if(u<0)return true;
 int w=(B+63)/64;Set av(size_t(H)*w,~U(0));vector<X> unions(B);
 if(B&63)for(int h=0;h<H;h++)av[h*w+w-1]=(U(1)<<(B&63))-1;
 for(Key k:a){
   int allowed=B-k.d;
   if(allowed<=0){u=k.d;return false;}
   const V& x=v[k.id];int p=-1;
   for(int j=0;j<(allowed+63)/64;j++){
     U s=av[x.h[0]*w+j];
     for(int z=1;z<x.n&&s;z++)s&=av[x.h[z]*w+j];
     if(s){int t=j*64+__builtin_ctzll(s);if(t<allowed)p=t;break;}
   }
   if(p<0){u=k.d;return false;}
   if(p>=B||hit(unions[p],x.x))abort();
   unions[p]=un(unions[p],x.x);
   for(int z=0;z<x.n;z++)av[x.h[z]*w+(p>>6)]&=~(U(1)<<(p&63));
 }
 return true;
}
static bool solve(Set p,int depth,X old,bool root){
 ++calls;int n=sz(p);if(n<=B)return true;
 if(chrono::steady_clock::now()>=until)return false;
 int h=-1;Set out(L),star(L);vector<Key>a;
 for(int pass=0;pass<3;pass++){
    int mx=-1;h=-1;
    for(int z=0;z<H;z++){
       int f=count(p,inc[z].data());if(f==n)return true;
       if(!hit(old,chords[z])&&f>mx){mx=f;h=z;}
    }
    if(h<0)return false;
    for(int j=0;j<L;j++){star[j]=p[j]&inc[h][j];out[j]=p[j]&~inc[h][j];}
    a.clear();
    for(int j=0;j<L;j++)for(U s=out[j];s;s&=s-1){
       int i=64*j+__builtin_ctzll(s);
       a.push_back({count(star,hood(i)),v[i].n,i});
    }
    int u;
    if(envelope(a,u)){envwins++;return true;}
    // For any excess, its selected star members number at most u:
    // all outsiders with d>u were packed successfully in the envelope.
    int before=n;
    for(Key x:a)if(min(x.d,u)+count(out,hood(x.id))<=B){
       drop(p,x.id);drop(out,x.id);--n;
    }
    for(int j=0;j<L&&n>B;j++)for(U s=star[j];s&&n>B;s&=s-1){
       int i=64*j+__builtin_ctzll(s);
       if(u+count(out,hood(i))<=B){drop(p,i);--n;}
    }
    cuts+=before-n;if(root)rootleft=n;
    if(n<=B||!sz(out))return true;
    if(before-n<max(5,n/50))break;
 }
 if(!depth||chrono::steady_clock::now()>=until)return false;
 old=un(old,chords[h]);
 vector<int> ids;for(Key x:a)if(has(p,x.id))ids.push_back(x.id);
 sort(ids.begin(),ids.end(),[](int i,int j){
    const V &x=v[i],&y=v[j];int a=__builtin_popcount(x.ear),b=__builtin_popcount(y.ear);
    if(a!=b)return a<b;if(x.ear!=y.ear)return x.ear<y.ear;
    if(x.n!=y.n)return x.n<y.n;return i<j;
 });
 int fails=0;
 auto batch=[&](auto&& self,int l,int r)->bool{
    if(chrono::steady_clock::now()>=until)return false;
    Set q(L);
    for(int z=l;z<r;z++){
       const U* y=hood(ids[z]);for(int j=0;j<L;j++)q[j]|=y[j];
    }
    for(int j=0;j<L;j++)q[j]&=p[j];int m=sz(q);
    bool ok=(m<=B)||(m<n&&solve(move(q),r-l==1?depth-1:0,old,false));
    if(!ok&&r-l>1){
       int mid=(l+r)/2;
       bool left=self(self,l,mid);if(!left&&!root)return false;
       bool right=self(self,mid,r);return left&&right;
    }
    if(!ok){fails++;return false;}
    for(int j=l;j<r;j++){drop(p,ids[j]);--n;}
    peels++;return true;
 };
 for(int l=0;l<(int)ids.size();){
    if(chrono::steady_clock::now()>=until)return false;
    int r=l+1;
    while(r<(int)ids.size()&&r-l<24&&v[ids[r]].ear==v[ids[l]].ear)r++;
    if(!batch(batch,l,r)&&!root)return false;l=r;
    if(root)rootleft=n;if(n<=B)return true;
 }
 if(!fails)return true;
 return root&&depth>1&&n<N&&solve(move(p),depth-1,{},false);
}
extern "C" int init(int k,int q,int* common){
 H=0;v.clear();chords.clear();X c[17][17]{};int ear[128]{};
 vector<int> ears;
 for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
   X x;if(H<64)x.a=U(1)<<H;else x.b=U(1)<<(H-64);
   c[i][j]=x;chords.push_back(x);
   if(j==i+2){ear[H]=1<<i;ears.push_back(H);}H++;
 }
 vector<X> g[17][17];int md=k-1-q;
 for(int d=1;d<=k;d++)for(int i=0;i+d<=k;i++){
   int j=i+d;if(d==1){g[i][j].push_back({});continue;}
   for(int s=i+1;s<j;s++){
     X add=un(c[i][s],c[s][j]);
     for(X x:g[i][s])for(X y:g[s][j]){
       X z=un(add,un(x,y));if(pc(z)<=md)g[i][j].push_back(z);
     }
   }
 }
 auto build=[](X x){
   V y;y.x=x;for(int b=0;b<2;b++)for(U s=b?x.b:x.a;s;s&=s-1)y.h[y.n++]=64*b+__builtin_ctzll(s);
   return y;
 };
 for(X x:g[0][k])if(pc(x)>=2){
    V y=build(x);for(int j=0;j<y.n;j++)y.ear|=ear[y.h[j]];v.push_back(y);
 }
 N=v.size();L=(N+63)/64;inc.assign(H,Set(L));
 slots=min(N,max(1,int(75000000ULL/(8*L))));tag.assign(slots,-1);
 cachehood.assign(size_t(slots)*L,0);
 for(int i=0;i<N;i++)for(int z=0;z<v[i].n;z++)inc[v[i].h[z]][i>>6]|=U(1)<<(i&63);
 // A high subfamily with a common non-ear is bounded by the whole
 // corresponding high star. For an ear, complete an outside witness
 // to a maximal window triangulation still missing that ear.
 vector<X> full[17][17];
 for(int d=1;d<k;d++)for(int i=0;i+d<k;i++){
   int j=i+d;if(d==1){full[i][j].push_back({});continue;}
   for(int s=i+1;s<j;s++)for(X x:full[i][s])for(X y:full[s][j])
     full[i][j].push_back(un(un(c[i][s],c[s][j]),un(x,y)));
 }
 vector<V> maxv;for(X x:full[0][k-1])maxv.push_back(build(un(x,c[0][k-1])));
 if(maxv.size()!=742900)abort();
 int cap=0;
 for(int h=0;h<H;h++)if(!ear[h])cap=max(cap,sz(inc[h]));
 for(int j=0;j<((int)ears.size()+1)/2;j++){
    int h=ears[j];vector<int> st;
    for(int i=0;i<N;i++)if(has(inc[h],i))st.push_back(i);
    int w=(st.size()+63)/64;
    Set small(size_t(H)*w),r(w);
    for(int i=0;i<(int)st.size();i++)for(int z=0;z<v[st[i]].n;z++)
       small[v[st[i]].h[z]*w+(i>>6)]|=U(1)<<(i&63);
    for(const V& x:maxv)if(!hit(x.x,chords[h])){
       fill(r.begin(),r.end(),0);
       for(int z=0;z<x.n;z++)for(int b=0;b<w;b++)r[b]|=small[x.h[z]*w+b];
       cap=max(cap,sz(r));
    }
 }
 *common=cap;return N;
}
extern "C" int run(int cap,int depth,double sec,long long* st){
 B=cap;calls=cuts=envwins=peels=0;rootleft=N;
 until=chrono::steady_clock::now()+chrono::milliseconds((int)(sec*1000));
 Set p(L,~U(0));if(N&63)p[L-1]=(U(1)<<(N&63))-1;
 bool ok=solve(move(p),depth,{},true);
 st[0]=calls;st[1]=cuts;st[2]=envwins;st[3]=peels;st[4]=rootleft;return ok;
}
'''
S=[0,208012,208012,149226,90440,48450,23256,9996,3808,1260,350,77,12,1]
ub=[0,788320,567839,347180,184589,87210,38760,15504,5508,1364,327,58,6,0]
def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)
def upper(w):
    return sum((w[t]-w[t-1])*ub[t] for t in range(1,14))
def poly(t,m):
    p=[t+1]
    for s in range(1,13):
        a,b=(2*m+s-1,2) if s<t else (m+s+1,1)
        p=[a*v+b*u for v,u in zip(p+[0],[0]+p)]
    return p
def gap(m):
    p=[[0]*13]+[poly(t,m) for t in range(1,14)]
    return [sum(S[t]*p[t][j]-(p[t][j]-p[t-1][j])*ub[t]
                for t in range(1,14)) for j in range(13)]

end=time.monotonic()+261
with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"envelope.so")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-x","c++","-",
                    "-std=c++17","-O3","-march=native","-shared","-fPIC","-o",so],
                   input=cpp,text=True,check=True)
    lib=ct.CDLL(so);st=(ct.c_longlong*5)();common=ct.c_int()
    for q,n in [(8,23242),(7,62002)]:
        if time.monotonic()>end-18:break
        assert lib.init(15,q,ct.byref(common))==n
        b=common.value
        assert q!=8 or b==4616
        print("k15 q",q,"common-chord high upper for nontrivial whole family",b,flush=True)
        for target in dict.fromkeys([(b+ub[q])//2,b,(b+2*ub[q])//3]):
            if target>=ub[q]:continue
            sec=min(end-time.monotonic()-1,49 if q==8 else 67)
            if sec<1:break
            start=time.monotonic()
            ok=lib.run(target,5,ct.c_double(sec),st)
            print("q",q,"empty-common cap",target,"CERTIFIED" if ok else "NOT CERTIFIED",
                  "pools/deletions/envelopes/peels/residual",list(st),
                  "seconds",round(time.monotonic()-start,2),flush=True)
            if ok:ub[q]=target
    hi=1
    while min(gap(hi))<0:hi*=2
    l=0
    while hi-l>1:
        m=(hi+l)//2
        if min(gap(m))>=0:hi=m
        else:l=m
    print("k15 nontrivial tail caps",ub[1:],"limit upper",
          upper([0]+[(t+1)*2**t for t in range(1,14)]),"ear",4**13,flush=True)
    for m in {1,hi-1,hi}:
        w=[0]+[W(m,t) for t in range(1,14)]
        ear=comb(2*(m+12),m+12)//(m+13)
        assert ear==sum(S[t]*w[t] for t in range(1,14))
        print("n",15+m,"ear minus nontrivial upper",ear-upper(w),flush=True)
    print("k15 ALL n >=",15+hi,"certified; scaled gap coefficients",gap(hi),flush=True)
```
