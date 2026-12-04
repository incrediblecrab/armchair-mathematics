```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil, subprocess
import networkx as nx

# All game tests use closed neighborhoods, including passes and repeated
# cop coordinates. A partial graph gives the cops only F and the robber B.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <vector>
using namespace std;
using U=uint32_t;
using A=array<U,25>;
using Counts=array<uint64_t,12>;
static U bit(int i){return U(1)<<i;}
static int pc(U x){return __builtin_popcount(x);}
static int ix(U x){return __builtin_ctz(x);}
static U all(int n){return bit(n)-1;}
static void edge(A& a,int i,int j){a[i]|=bit(j);a[j]|=bit(i);}
static bool dfs6(const A& f,const A& b,int v,U free,int dep){
 if(dep==6)return true;
 U z=free&f[v]; U tail=free&~(b[v]|bit(v));
 for(;z;z&=z-1)if(dfs6(f,b,ix(z),tail,dep+1))return true;
 return false;
}
static bool p6(const A& f,const A& b,int n){
 for(int i=0;i<n;i++)if(dfs6(f,b,i,all(n)^bit(i),1))return true;
 return false;
}
static bool evades(const A& f,const A& b,int n,int k,U dom){
 int total=1;for(int j=0;j<k;j++)total*=n;
 vector<U> s(total),im(total),tmp(total);
 U nf[25],nb[25];
 for(int i=0;i<n;i++){nf[i]=f[i]|bit(i);nb[i]=b[i]|bit(i);}
 for(int z=0;z<total;z++){
  U w=dom;int t=z;for(int j=0;j<k;j++,t/=n)w&=~nf[t%n];
  if(!w)return false;s[z]=w;
 }
 U tab[4][256]={};
 for(int h=0;8*h<n;h++)for(int z=1;z<256;z++){
  int j=8*h+ix(z);tab[h][z]=tab[h][z&(z-1)]|(j<n?nb[j]:0);
 }
 for(;;){
  for(int z=0;z<total;z++){U w=s[z];
   im[z]=tab[0][w&255]|tab[1][(w>>8)&255]|tab[2][(w>>16)&255]|tab[3][w>>24];}
  int stride=1;
  for(int j=0;j<k;j++,stride*=n){
   for(int base=0;base<total;base+=stride*n)for(int t=0;t<stride;t++)
    for(int v=0;v<n;v++){U w=~U(0);
     for(U m=nf[v];m&&w;m&=m-1)w&=im[base+t+stride*ix(m)];
     tmp[base+t+stride*v]=w;
    }
   im.swap(tmp);
  }
  bool changed=false;for(int z=0;z<total;z++){
   U w=s[z]&im[z];if(!w)return false;changed|=(w!=s[z]);s[z]=w;
  }if(!changed)return true;
 }
}
extern "C" int check(const U* ptr,int n,int k,U dom){
 A a{};copy(ptr,ptr+n,a.begin());if(p6(a,a,n))return -1;
 return k?int(evades(a,a,n,k,dom)):0;
}
using emit_t=void(*)(const U*,int);
struct Search{
 int n,r,d,k; A u{};
 vector<U> rows;vector<vector<int>> opts,aut;
 vector<int> picked; Counts L{};emit_t emit;
 chrono::steady_clock::time_point end;bool cutoff=false;
 bool expired(){return cutoff||(cutoff=chrono::steady_clock::now()>end);}
 bool structural(const A& f,const A& b,int sz){
  for(int i=0;i<n;i++){
   for(int j=0;j<n;j++)if(i!=j&&!(b[i]&~(f[j]|bit(i)|bit(j))))return false;
   U rest=all(n)&~(f[i]|bit(i)),must=rest&~b[i];
   while(must&rest){
    U a=must&rest,fr=a&-a,reach=fr;
    while(fr){U z=0;for(U l=fr;l;l&=l-1)z|=b[ix(l)];
     fr=z&rest&~reach;reach|=fr;
    }if(pc(reach)<sz)return false;
    rest&=~reach;
   }
  }return true;
 }
 void fill(A f,A b){
  if((++L[5]&1023)==0&&expired())return;if(cutoff)return;
  for(int i=0;i<n;i++){
   if(pc(f[i])>d){L[6]++;return;}
   if(pc(f[i])==d){for(U z=b[i]&~f[i];z;z&=z-1)b[ix(z)]&=~bit(i);b[i]=f[i];}
  }
  if(!structural(f,b,k==1?4:10)){L[7]++;return;}
  if(p6(f,b,n)){L[8]++;return;}
  int a=-1,c=-1,score=-1000,cnt=0;
  for(int i=r+1;i<n;i++)for(U z=b[i]&~f[i]&~all(i+1);z;z&=z-1){
   int j=ix(z);cnt++;
   int v=3*(pc(f[i])+pc(f[j]))-pc(b[i]^f[i])-pc(b[j]^f[j]);
   if(v>score){a=i;c=j;score=v;}
  }
  if(!cnt){
   L[9]++;if(evades(f,f,n,k+1,all(n))){L[11]++;emit(f.data(),n);}return;
  }
  if(!evades(f,b,n,k,all(r))||!evades(f,b,n,k+1,all(n))){L[10]++;return;}
  A bb=b;bb[a]&=~bit(c);bb[c]&=~bit(a);fill(f,bb);
  edge(f,a,c);fill(f,b);
 }
 void walk(int first,A f,A b){
  if((++L[2]&4095)==0&&expired())return;if(cutoff)return;
  int h=r+1+int(picked.size());
  if(h==n){
   for(auto& g:aut){
    vector<int> q;for(int x:picked)q.push_back(g[x]);
    sort(q.begin(),q.end());if(q<picked)return;
   }
   L[3]++;if(!structural(f,b,k==1?4:10)||!evades(f,b,n,k,all(r)))return;
   L[4]++;fill(f,b);return;
  }
  int room=0;U blocked=0;for(int j=0;j<r;j++){
   room+=d-pc(f[j]);if(pc(f[j])>=d)blocked|=bit(j);
  }if(room<n-h)return;
  for(int a=first;a<(int)rows.size()&&!cutoff;a++){
   U x=rows[a];if(x&blocked)continue;
   U forced=x|bit(r),possible=forced;bool ok=true;
   for(int j=0;j<(int)picked.size();j++){
    int o=opts[a][picked[j]];if(!o){ok=false;break;}
    if(o==2)forced|=bit(r+1+j);if(o&2)possible|=bit(r+1+j);
   }
   if(!ok||pc(forced)>d)continue;
   for(U z=forced;z&&ok;z&=z-1)if(pc(f[ix(z)])>=d)ok=false;
   if(!ok)continue;A ff=f,bb=b;
   for(U z=forced;z;z&=z-1)edge(ff,ix(z),h);
   for(U z=possible;z;z&=z-1)edge(bb,ix(z),h);
   picked.push_back(a);walk(a,ff,bb);picked.pop_back();
  }
 }
 void run(){
  U sat=0;for(int i=0;i<r;i++){if(pc(u[i])>d)return;if(pc(u[i])==d)sat|=bit(i);}
  for(U x=1;x<bit(r);x++){
   if((x&sat)||pc(x)+1>d)continue;
   A f=u;for(U z=x|bit(r);z;z&=z-1)edge(f,ix(z),r+1);
   if(!p6(f,f,r+2)&&evades(f,f,r+2,k,all(r)))rows.push_back(x);
  }
  L[0]=rows.size();if(rows.empty())return;
  int t=rows.size();opts.assign(t,vector<int>(t));
  for(int i=0;i<t;i++)for(int j=i;j<t;j++){
   A f=u;for(U z=rows[i]|bit(r);z;z&=z-1)edge(f,ix(z),r+1);
   for(U z=rows[j]|bit(r);z;z&=z-1)edge(f,ix(z),r+2);
   int o=0;for(int e=0;e<2;e++){
    if(e)edge(f,r+1,r+2);
    if(!p6(f,f,r+3)&&evades(f,f,r+3,k,all(r)))o|=1<<e;
   }opts[i][j]=opts[j][i]=o;
  }
  if(r<=8){
   vector<int> g(r);iota(g.begin(),g.end(),0);
   do{
    bool ok=true;for(int i=0;i<r&&ok;i++){
     if(pc(u[i])!=pc(u[g[i]])){ok=false;break;}
     for(int j=0;j<i&&ok;j++)if(bool(u[i]&bit(j))!=bool(u[g[i]]&bit(g[j])))ok=false;
    }if(!ok)continue;
    vector<int> tr;
    for(U x:rows){U w=0;for(U z=x;z;z&=z-1)w|=bit(g[ix(z)]);
     tr.push_back(lower_bound(rows.begin(),rows.end(),w)-rows.begin());}
    aut.push_back(tr);
   }while(next_permutation(g.begin(),g.end()));
  }L[1]=aut.size();walk(0,u,u);
 }
};
extern "C" int work(const U* ptr,int r,int d,int k,double secs,uint64_t* L,emit_t emit){
 Search s;s.r=r;s.d=d;s.n=r+d+1;s.k=k;s.emit=emit;copy(ptr,ptr+r,s.u.begin());
 s.end=chrono::steady_clock::now()+chrono::milliseconds(int(secs*1000));
 s.run();copy(s.L.begin(),s.L.end(),L);return !s.expired();
}
'''
def experiment(lib):
    U=ct.c_uint32
    cbtype=ct.CFUNCTYPE(None,ct.POINTER(U),ct.c_int)
    lib.check.argtypes=[ct.POINTER(U),ct.c_int,ct.c_int,U]
    lib.work.argtypes=[ct.POINTER(U),ct.c_int,ct.c_int,ct.c_int,ct.c_double,
                       ct.POINTER(ct.c_uint64),cbtype]
    def check(A,k,dom=None):
        return lib.check((U*len(A))(*A),len(A),k,(1<<len(A))-1 if dom is None else dom)
    def add(A,m):
        return tuple(v|(((m>>i)&1)<<len(A)) for i,v in enumerate(A))+(m,)
    def graph(A):
        g=nx.Graph()
        g.add_nodes_from(range(len(A)))
        g.add_edges_from((i,j) for i in range(len(A)) for j in range(i) if A[i]>>j&1)
        return g
    class Iso:
        def __init__(self): self.bins=defaultdict(list); self.out=[]
        def save(self,A):
            k=tuple(sorted((v.bit_count(),tuple(sorted(A[i].bit_count() for i in range(len(A)) if v>>i&1))) for v in A))
            g=graph(A)
            if any(nx.is_isomorphic(g,h) for h in self.bins[k]): return
            self.bins[k].append(g); self.out.append(A)
    def run(R,d,k,limit,save):
        L=(ct.c_uint64*12)()
        cb=cbtype(lambda p,n:save(tuple(p[:n])))
        ok=lib.work((U*len(R))(*R),len(R),d,k,max(.005,limit-monotonic()),L,cb)
        return bool(ok),tuple(L)
    atlas=defaultdict(list)
    for g in nx.graph_atlas_g():
        if len(g)>=4 and nx.is_connected(g):
            atlas[len(g)].append(tuple(sum(1<<j for j in g[i]) for i in range(len(g))))
    inner={r:[R for R in a if check(R,1)==1] for r,a in atlas.items()}
    @lru_cache(None)
    def eight(d):
        t=monotonic(); iso=Iso()
        for A in atlas[7]:
            if max(m.bit_count() for m in A)>d or check(A,0)<0: continue
            for x in range(1,128):
                if x.bit_count()>d or any(A[i].bit_count()>=d for i in range(7) if x>>i&1): continue
                B=add(A,x)
                if check(B,1)==1: iso.save(B)
        c4=(10,5,10,5)
        iso.out.append(c4+tuple(x<<4 for x in c4))
        print("inner order 8 cap",d,"connected resistant plus disconnected 4+4",len(iso.out)-1,1,
              "sec",round(monotonic()-t,2),flush=True)
        return iso.out
    def shapes(n,d):
        return 2*(n-6)<=6*(d-2) or any((d+1)*(a+b)-2*a*b>=n for a in range(1,d+1) for b in range(a,d+1) if a+b<=n)
    global_end=monotonic()+253
    parents=[]; cats={}
    for n in (10,11,12,13):
        t=monotonic(); iso=Iso(); inherited=0
        for A in parents:
            for x in range(1,1<<(n-1)):
                B=add(A,x)
                if check(B,2)==1: iso.save(B)
        inherited=len(iso.out); complete=True; D={}
        for d in range(3,n-4):
            if not shapes(n,d): continue
            r=n-d-1
            if r>8: complete=False; D[d]='residual too large'; continue
            cores=eight(d) if r==8 else inner[r]
            counts=Counter(); ledger=[0]*12
            for R in cores:
                if max(v.bit_count() for v in R)>d: continue
                if monotonic()>global_end-20: complete=False; break
                ok,L=run(R,d,1,global_end-20,iso.save)
                if not ok: complete=False; break
                counts['cores']+=1
                counts['viable']+=bool(L[0])
                for i,z in enumerate(L): ledger[i]+=z
            D[d]=(dict(counts),ledger)
            print("parentless root replay",n,d,D[d],"complete so far",complete,flush=True)
        print("P6-free connected resistant residuals",n,"parent-extended",inherited,
              "total",len(iso.out),"complete",complete,"seconds",round(monotonic()-t,2),flush=True)
        parents=iso.out; cats[n]=parents
        if not complete: break
    for r,A0 in cats.items():
        viable=[]; led=Counter(); t=monotonic()
        for j,A in enumerate(A0):
            if monotonic()>global_end: break
            V=add(A,0); dom=(1<<r)-1; rows=[]
            for x in range(1,1<<r):
                B=add(V,x|(1<<r))
                if check(B,2,dom)==1: rows.append(x)
            led['residuals checked']+=1
            if rows: viable.append((A,tuple(rows)))
        print("outer viable types",r,"checked/of",led['residuals checked'],len(A0),
              "count",len(viable),"row-count histogram",dict(Counter(len(q) for A,q in viable)),
              "type/row keys",[(sha256(repr(A).encode()).hexdigest()[:12],q) for A,q in viable],
              "seconds",round(monotonic()-t,2),flush=True)
        for n in (22,23,24):
            d=n-1-r
            ledger=[0]*12; survivors=Iso(); done=0
            for A,q in viable:
                if monotonic()>global_end: break
                ok,L=run(A,d,2,global_end,survivors.save)
                if not ok: break
                done+=1
                for i,z in enumerate(L): ledger[i]+=z
            print("either outer anchor: exact n,Delta",n,d,"viable residuals covered",done,"/",len(viable),
                  "ledger",ledger,"exact 4-cop survivors",survivors.out,flush=True)
    if 13 in cats:
        print("replayable order-13 residual representatives:",
              [','.join(map(str,A)) for A in cats[13]],flush=True)

with TemporaryDirectory() as tmp:
    p=Path(tmp); (p/'exact.cpp').write_text(src)
    cc=next((x for x in ('c++','g++','clang++') if shutil.which(x)),None)
    if cc is None:
        print("Native compiler unavailable; native census not run.")
    else:
        subprocess.run([cc,'-O3','-std=c++17','-shared','-fPIC',str(p/'exact.cpp'),
                        '-o',str(p/'exact.so')],check=True)
        experiment(ct.CDLL(str(p/'exact.so')))
```
