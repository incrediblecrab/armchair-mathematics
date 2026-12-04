```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess
import networkx as nx

# Rebuild the 13-vertex parents from the preceding replay. Only the single
# noninherited representative is supplied at order 13.
parents12=[
(3234,261,522,3220,296,529,3968,73,82,100,73,73),
(1186,2309,522,1172,2344,529,3968,73,82,100,73,82),
(3234,261,522,3220,296,529,3968,2121,82,100,73,201),
(3234,2309,2570,1172,296,529,1920,73,2130,100,73,263),
(1186,261,2570,1172,2344,529,1920,2121,82,100,2121,1172),
(1186,261,2570,3220,2344,529,1920,2121,82,100,2121,1180),
(3234,261,522,3220,296,529,3968,2121,82,100,2121,1225),
(2210,2309,1546,1172,1320,2577,896,3145,82,100,156,163),
(162,261,3594,3220,3368,529,896,3145,82,100,2204,1180),
(2210,261,1546,3220,1320,529,2944,3145,82,100,2204,1225),
(354,1541,2314,596,1320,2577,3081,3840,149,170,210,228),
(674,2309,1546,2196,808,3089,3968,1097,1106,85,484,106),
(674,2309,1546,2196,808,3089,3968,1353,1234,85,484,106),
(1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
(682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)]
extra13=(1826,2373,4618,1044,2344,4689,7202,7936,4243,2213,201,722,484)

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <numeric>
#include <chrono>
using namespace std;
using U=uint32_t;using G=array<U,25>;using Clock=chrono::steady_clock;
int pc(U x){return __builtin_popcount(x);}int vi(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}U all(int n){return bit(n)-1;}
void ed(G& f,int i,int j){f[i]|=bit(j);f[j]|=bit(i);}
G add(G f,int n,U x){for(U z=x;z;z&=z-1)ed(f,n,vi(z));return f;}
bool path(const G& f,const G& b,int i,U rem,int k){
 if(k==1)return true;U cs=f[i]&rem;U tail=rem&~(b[i]|bit(i));
 for(;cs;cs&=cs-1)if(path(f,b,vi(cs),tail,k-1))return true;return false;
}
bool p6(const G& f,const G& b,int n){
 for(int i=0;i<n;i++)if(path(f,b,i,all(n)^bit(i),6))return true;return false;
}
// For an already P6-free graph, tabulate exactly those attachment masks
// that make a path on the new vertex and five old vertices. Encode the
// 32 possible projections of each mask on that five-set once.
vector<char> extensions(const G& a,int n){
 vector<char> ok(bit(n),1);array<int,5> I{};
 for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)for(int w=v+1;w<n;w++)
 for(int y=w+1;y<n;y++)for(int z=y+1;z<n;z++){
  I={u,v,w,y,z};G h{};U mask=0;for(int j=0;j<5;j++){
   mask|=bit(I[j]);for(int i=0;i<j;i++)if(a[I[j]]&bit(I[i]))ed(h,i,j);
  }
  int ec=0;for(int i=0;i<5;i++)ec+=pc(h[i]);
  if(ec!=6&&ec!=8)continue;
  for(U t=1;t<32;t++){
   if(ec+2*pc(t)!=10)continue;G k=add(h,5,t);
   int one=0,two=0;for(int i=0;i<6;i++){one+=pc(k[i])==1;two+=pc(k[i])==2;}
   if(one!=2||two!=4||!p6(k,k,6))continue;
   U lift=0;for(U l=t;l;l&=l-1)lift|=bit(I[vi(l)]);
   U free=all(n)^mask,s=free;for(;;){ok[s|lift]=0;if(!s)break;s=(s-1)&free;}
  }
 }return ok;
}
bool ev(const G& f,const G& b,int n,int k,U dom){
 int total=1;for(int j=0;j<k;j++)total*=n;
 vector<U> s(total),im(total),tmp(total);G nf{};
 for(int i=0;i<n;i++)nf[i]=f[i]|bit(i);
 for(int z=0;z<total;z++){U w=dom;int t=z;
 for(int j=0;j<k;j++,t/=n)w&=~nf[t%n];if(!w)return false;s[z]=w;}
 U tab[4][256]={};for(int j=0;8*j<n;j++)for(U z=1;z<256;z++){
 int i=8*j+vi(z);tab[j][z]=tab[j][z&(z-1)]|(i<n?b[i]|bit(i):0);}
 for(;;){
 for(int z=0;z<total;z++){U m=s[z];im[z]=tab[0][m&255]|tab[1][(m>>8)&255]|tab[2][(m>>16)&255]|tab[3][m>>24];}
 int stride=1;for(int j=0;j<k;j++,stride*=n){
 for(int base=0;base<total;base+=stride*n)for(int t=0;t<stride;t++)for(int i=0;i<n;i++){
 U w=~0u;for(U v=nf[i];v&&w;v&=v-1)w&=im[base+t+stride*vi(v)];
 tmp[base+t+stride*i]=w;}im.swap(tmp);}
 bool changed=false;for(int z=0;z<total;z++){U w=s[z]&im[z];if(!w)return false;changed|=s[z]!=w;s[z]=w;}
 if(!changed)return true;}
}
using Emit=void(*)(const U*,int);
struct Job{
 int r,d,k,n;G f0{};Emit emit; vector<U> rows;vector<vector<unsigned char>> opt;
 vector<int> q;uint64_t L[10]={}; Clock::time_point end;bool stop=false;
 bool late(){return stop||(stop=Clock::now()>end);}
 bool structural(const G& f,const G& b){
 for(int i=0;i<n;i++){
 for(int j=0;j<n;j++)if(i!=j&&!(b[i]&~(f[j]|bit(i)|bit(j))))return false;
 U rem=all(n)&~(f[i]|bit(i)),must=rem&~b[i];
 while(rem&must){U z=rem&must,fr=z&-z,reach=fr;while(fr){
 U nb=0;for(U t=fr;t;t&=t-1)nb|=b[vi(t)];fr=nb&rem&~reach;reach|=fr;
 }if(pc(reach)<(k==1?4:10))return false;rem&=~reach;}
 }return true;
 }
 void finish(G f,G b){
 if(stop)return;
 for(int i=0;i<n;i++){
 if(pc(f[i])>d)return;
 if(pc(f[i])==d){for(U z=b[i]&~f[i];z;z&=z-1)b[vi(z)]&=~bit(i);b[i]=f[i];}}
 if(!structural(f,b)||p6(f,b,n))return;
 int a=-1,c=-1,score=-1000;
 for(int i=r+1;i<n;i++)for(U z=b[i]&~f[i]&~all(i+1);z;z&=z-1){
 int j=vi(z),s=3*(pc(f[i])+pc(f[j]))-pc(b[i]^f[i])-pc(b[j]^f[j]);
 if(s>score){a=i;c=j;score=s;}}
 if(a<0){L[6]++;if(ev(f,b,n,k+1,all(n))){L[7]++;emit(f.data(),n);}return;}
 if(!ev(f,b,n,k,all(r))||!ev(f,b,n,k+1,all(n)))return;
 if((++L[5]&255)==0&&late())return;
 G bb=b;bb[a]&=~bit(c);bb[c]&=~bit(a);finish(f,bb);ed(f,a,c);finish(f,b);
 }
 void walk(int first,const G& f,const G& b){
 if((++L[2]&16383)==0&&late())return;if(stop)return;
 int h=r+1+q.size();
 U blocked=0;int room=0;
 for(int i=0;i<r;i++){room+=d-pc(f[i]);if(pc(f[i])==d)blocked|=bit(i);}
 if(room<n-h)return;
 if(h==n){
 L[3]++;if(!structural(f,b))return;
 // A fast domination test before allocating the fixed-point game.
 for(int i=0;i<n;i++)if(!(all(r)&~(f[i]|bit(i))))return;
 if(!ev(f,b,n,k,all(r)))return;L[4]++;finish(f,b);return;
 }
 for(int j=first;j<(int)rows.size()&&!stop;j++){
 U x=rows[j];if(x&blocked)continue;if(room-pc(x)<n-h-1)continue;
 U lo=x|bit(r),hi=lo; bool ok=true;
 for(int i=0;i<(int)q.size();i++){int o=opt[j][q[i]];
 if(!o){ok=false;break;}if(o==2)lo|=bit(r+1+i);if(o&2)hi|=bit(r+1+i);}
 if(!ok||pc(lo)>d)continue;
 for(U z=lo;z&&ok;z&=z-1)ok=pc(f[vi(z)])<d;if(!ok)continue;
 q.push_back(j);walk(j,add(f,h,lo),add(b,h,hi));q.pop_back();
 }}
 void run(){
 U sat=0;for(int i=0;i<r;i++){if(pc(f0[i])>d)return;if(pc(f0[i])==d)sat|=bit(i);}
 auto ok=extensions(f0,r);
 for(U x=1;x<bit(r);x++)if(ok[x]&&!(x&sat)&&pc(x)+1<=d){
 G a=add(f0,r+1,x|bit(r));
 if(!p6(a,a,r+2)&&ev(a,a,r+2,k,all(r)))rows.push_back(x);}
 L[0]=rows.size();if(rows.empty())return;
 int t=rows.size();opt.assign(t,vector<unsigned char>(t));
 for(int i=0;i<t;i++)for(int j=i;j<t;j++){
 G a=add(add(f0,r+1,rows[i]|bit(r)),r+2,rows[j]|bit(r));int o=0;
 for(int e=0;e<2;e++){if(e)ed(a,r+1,r+2);
 if(!p6(a,a,r+3)&&ev(a,a,r+3,k,all(r)))o|=1<<e;}
 opt[i][j]=opt[j][i]=o;}L[1]=1;walk(0,f0,f0);
 }
};
extern "C" int check(const U* ptr,int n,int k){G a{};copy(ptr,ptr+n,a.begin());
 return !p6(a,a,n)&&(!k||ev(a,a,n,k,all(n)));}
extern "C" void grow(const U* ptr,int n,int k,int cap,Emit cb){
 G a{};copy(ptr,ptr+n,a.begin());auto ok=extensions(a,n);U sat=0;
 for(int i=0;i<n;i++)if(pc(a[i])>=cap)sat|=bit(i);
 for(U x=1;x<bit(n);x++)if(ok[x]&&!(x&sat)&&pc(x)<=cap){
 G b=add(a,n,x);if(!k||ev(b,b,n+1,k,all(n+1)))cb(b.data(),n+1);}
}
extern "C" int job(const U* ptr,int r,int d,int k,double secs,uint64_t* L,Emit cb){
 Job j;j.emit=cb;j.r=r;j.d=d;j.k=k;j.n=r+d+1;copy(ptr,ptr+r,j.f0.begin());
 j.end=Clock::now()+chrono::milliseconds(int(1000*secs));j.run();
 copy(j.L,j.L+10,L);return !j.late();}
'''
def run(lib):
    U=ct.c_uint32; cbtype=ct.CFUNCTYPE(None,ct.POINTER(U),ct.c_int)
    lib.check.argtypes=[ct.POINTER(U),ct.c_int,ct.c_int]
    lib.grow.argtypes=[ct.POINTER(U),ct.c_int,ct.c_int,ct.c_int,cbtype]
    lib.job.argtypes=[ct.POINTER(U),ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.POINTER(ct.c_uint64),cbtype]
    def arr(A): return (U*len(A))(*A)
    def check(A,k): return lib.check(arr(A),len(A),k)
    class Iso:
        def __init__(self): self.out=[]; self.bins=defaultdict(list)
        def save(self,A):
            k=tuple(sorted((v.bit_count(),tuple(sorted(A[i].bit_count() for i in range(len(A)) if v>>i&1))) for v in A))
            g=nx.Graph();g.add_nodes_from(range(len(A)))
            g.add_edges_from((i,j) for i in range(len(A)) for j in range(i) if A[i]>>j&1)
            if any(nx.is_isomorphic(g,h) for h in self.bins[k]): return
            self.bins[k].append(g); self.out.append(A)
    def callback(save): return cbtype(lambda p,n:save(tuple(p[:n])))
    def grow(A,k,cap,target): lib.grow(arr(A),len(A),k,cap,callback(target.save))
    def job(R,d,k,seconds,save):
        L=(ct.c_uint64*10)(); ok=lib.job(arr(R),len(R),d,k,max(.005,seconds),L,callback(save))
        return ok,list(L)
    t0=monotonic(); deadline=t0+264
    iso13=Iso()
    for A in parents12: grow(A,2,24,iso13)
    assert len(iso13.out)==83 and check(extra13,2)
    iso13.save(extra13)
    iso14=Iso()
    for A in iso13.out: grow(A,2,24,iso14)
    inherited=len(iso14.out)
    print("order 14 inherited",inherited,"from",len(iso13.out),"seconds",round(monotonic()-t0,1),flush=True)

    def outer(cores,label):
        t=monotonic(); L=[0]*10; hist=Counter(); found=[]; tested=0; viable=[]
        for i,A in enumerate(cores):
            if monotonic()>deadline: break
            ok,q=job(A,9,2,deadline-monotonic(),found.append)
            if not ok: break
            tested+=1
            if q[0]:
                viable.append(i); hist[q[0]]+=1
            for j,z in enumerate(q): L[j]+=z
        print("n=24, Delta=9",label,"completed",tested,"/",len(cores),
              "viable histogram",dict(hist),"residual indices",viable,"ledger",L,
              "4-cop survivors",found,"sec",round(monotonic()-t,1),flush=True)
    outer(iso14.out[:],"inherited")
    atlas=defaultdict(list)
    for g in nx.graph_atlas_g():
        if len(g)>=4 and nx.is_connected(g):
            A=tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
            if check(A,0): atlas[len(A)].append(A)
    def join_components(A,B): return A+tuple(m<<len(A) for m in B)
    c4=(10,5,10,5)
    @lru_cache(None)
    def connected_at(r,d):
        if r<=7: return [A for A in atlas[r] if max(m.bit_count() for m in A)<=d]
        iso=Iso()
        for A in connected_at(r-1,d): grow(A,0,d,iso)
        return iso.out
    completed=[]
    # Increasing cost rather than increasing degree: do not leave the
    # tight capacity, order-nine residual or 4+4/4+5 cases for last.
    for d,sec in ((4,50),(5,30),(6,34),(9,14),(7,75),(8,52)):
        if monotonic()>deadline-3: break
        t=monotonic(); r=13-d
        cores=[A for A in connected_at(r,d) if check(A,1)]
        if r==8: cores.append(join_components(c4,c4))
        if r==9: cores.extend(join_components(c4,B) for B in atlas[5] if check(B,1))
        limit=min(t+sec,deadline-2); L=[0]*10; count=0; old=len(iso14.out)
        for A in cores:
            if monotonic()>limit: break
            ok,q=job(A,d,1,limit-monotonic(),iso14.save)
            if not ok: break
            count+=1
            for i,z in enumerate(q): L[i]+=z
        if count==len(cores): completed.append(d)
        print("parentless 14, inner degree",d,"cores",count,"/",len(cores),
              "new",len(iso14.out)-old,"new adjacency",iso14.out[old:],
              "ledger",L,"seconds",round(monotonic()-t,1),flush=True)
    outer(iso14.out[inherited:],"new parentless classes actually recovered")
    print("complete parentless degrees",completed,"14-class total recovered",len(iso14.out),
          "sorted-representative digest",sha256(repr(sorted(iso14.out)).encode()).hexdigest(),flush=True)

with TemporaryDirectory() as td:
    p=Path(td); (p/'replay.cpp').write_text(src)
    subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(p/'replay.cpp'),'-o',str(p/'replay.so')],check=True)
    run(ct.CDLL(str(p/'replay.so')))
```
