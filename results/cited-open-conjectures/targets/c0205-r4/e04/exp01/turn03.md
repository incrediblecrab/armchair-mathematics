```python
from pathlib import Path
from collections import Counter
from itertools import product
from math import comb, factorial
import ctypes, hashlib, json, statistics, subprocess, tempfile, time
import networkx as nx

W = Path(tempfile.mkdtemp(prefix="h311-",dir=".")).resolve()
profiles = [(0,4,7,3,10),(0,5,6,3,9),(0,5,6,3,10),(0,5,6,4,10),(1,5,5,2,11)]
def rooted(g,c,u,v):
    a = sorted(rooted(g,c,w,u) for w in g[u] if w!=v)
    key = (c[u],tuple(k for k,m in a))
    from math import prod
    return key,prod(m for k,m in a)*prod(factorial(n) for n in Counter(k for k,m in a).values())
def stock(n):
    lib = {}
    for G in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        g = [list(G[i]) for i in range(n)]
        centers = list(nx.center(G))
        b = nx.bipartite.color(G)
        for flip in (0,1):
            c=[b[i]^flip for i in range(n)]
            z=min(rooted(g,c,i,-1) for i in centers)
            # Two centers, if present, have different colors.
            lib[z[0]]=(z[1],g,c,centers)
    return lib
stocks={i:stock(i) for i in range(1,13)}
def trees(a,b):
    return int(a+b==1) if a*b==0 else a**(b-1)*b**(a-1)
def forests(profile):
    r,p,q,l,h=profile; n=11+r
    sets=[(k,) for k in stocks[n]] if h==n-1 else [
        (k,z) for i in range(1,n//2+1) for k,z in product(stocks[i],stocks[n-i])
        if i!=n-i or k<=z]
    lib={k:val for d in stocks.values() for k,val in d.items()}
    rows={}
    for ks in sets:
        if sum(lib[k][2].count(0) for k in ks)!=q+r: continue
        g=[]; c=[]; a=2 if len(ks)==2 and ks[0]==ks[1] else 1
        for k in ks:
            aut,G,col,center=lib[k]; off=len(g); a*=aut
            g.extend([[w+off for w in ns] for ns in G]); c+=col
        A=[i for i in range(n) if c[i]==0]; B=[i for i in range(n) if c[i]==1]
        marks=[(None,None)] if not r else [(u,v) for u,v in product(A,B) if v not in g[u]]
        for u,v in marks:
            if r:
                d=c.copy(); d[u]=2;d[v]=3
                key,aut=min(rooted(g,d,i,-1) for i in center)
            else: key,aut=ks,a
            if key in rows: continue
            label=dict(zip((i for i in A if i!=u),range(p,p+q)))
            label.update(zip((i for i in B if i!=v),range(p)))
            if r: label[u]=label[v]=10
            E=tuple(sorted((label[i],label[j]) for i in A for j in g[i]))
            assert len(E)==h and all(i!=j for i,j in E)
            group=factorial(p)*factorial(q)
            assert group%aut==0
            rows[key]=(E,group//aut)
    t,b=q+r,p+r
    expected=(trees(t,b)*(t*b-r*h)//(t*b) if h==n-1 else
        sum(comb(t,i)*comb(b,j)*trees(i,j)*trees(t-i,b-j)
            for i in range(t+1) for j in range(b+1))//2)
    assert sum(m for E,m in rows.values())==expected
    return sorted(rows.values())

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
struct Cut { int x,y; U bits{}; array<unsigned char,11> ci{},to{}; };
static vector<Cut> cuts;
static int p,q,r,l,h,P,Q,C,T,sc,st;
static int pc(int m){return __builtin_popcount((unsigned)m);}
extern "C" int init(int R,int A,int B,int L,int H){
 r=R;p=A;q=B;l=L;h=H;P=(1<<p)-1;Q=((1<<q)-1)<<p;C=P|(r<<10);T=Q|(r<<10);
 sc=h-l-p-4*r;st=h-l-q-4*r;cuts.clear();int lightcap=l-(3-r)+1;
 for(int s=0;s<2048;s++)if(pc(s)==2){int rest=2047^s;
  for(int x=(rest-1)&rest;x;x=(x-1)&rest){int y=rest^x;
   if(pc(x)<2 || pc(y)<2)continue;
   Cut c{}; c.x=x;c.y=y;
   int up=0,ut=0,lo=0,li=0;bool ok=true;
   for(int i=0;i<11;i++){int b=1<<i,out=(2047^b)&((x&b)?~y:-1),in=(2047^b)&((y&b)?~x:-1);
    if(P&b){int a=pc(out&C);ok &= a+min(lightcap,pc(out&Q))>=3;up+=min(3,a);lo+=max(0,3-a);}
    if(Q&b){int a=pc(in&T);ok &= a+min(lightcap,pc(in&P))>=3;ut+=min(3,a);li+=max(0,3-a);}
    c.ci[i]=pc(in&P);c.to[i]=pc(out&Q);
   }
   if(!ok||up<3*p-l||ut<3*q-l||lo>l||li>l)continue;
   for(int u=p;u<11;u++)if(x&(1<<u))for(int j=0;j<p+r;j++)
    if(y&(1<<(j==p?10:j)))c.bits|=U(1)<<((u-p)*(p+r)+j);
   if(c.bits)cuts.push_back(c);
  }
 }
 return cuts.size();
}
struct Opt{int x,y;};
using Dom=array<vector<Opt>,11>;
// All inclusion-minimal nonempty masks; supersets cannot improve disjointness.
static vector<int> minimal(vector<int> a){
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
 vector<int> z;for(int x:a){bool good=true;for(int w:z)if((x&w)==w){good=false;break;}if(good)z.push_back(x);}
 return z;
}
static bool revise(Dom& d,const vector<int>& group,int vertex,bool head){
 if(group.size()<2)return false;
 bool changed=false;int pool=(head?P:Q)&~(1<<vertex);
 int need=max(0,4-(int)group.size());
 for(int e:group){
  vector<int> states{0};
  for(int f:group)if(f!=e){
   vector<int> masks;for(auto a:d[f])masks.push_back(head?a.x:a.y);
   masks=minimal(masks);vector<int> next;
   bool seen[2048]{};
   for(int w:states)for(int z:masks)if(!(z&w)&&!seen[z|w]){
    seen[z|w]=true;next.push_back(z|w);
   }
   states=minimal(next);
  }
  // Also reserve the minimum required nonheavy neighbors of the common endpoint.
  vector<int> remaining;
  for(int w:states){int free=pool&~w;
   for(int z=free;;z=(z-1)&free){if(pc(z)==need)remaining.push_back(w|z);if(!z)break;}
  }
  remaining=minimal(remaining);
  int support[2048];fill(support,support+2048,-1);
  auto &a=d[e];auto end=remove_if(a.begin(),a.end(),[&](Opt o){
   int z=head?o.x:o.y;
   if(support[z]<0){support[z]=0;for(int w:remaining)if(!(w&z)){support[z]=1;break;}}
   return !support[z];
  });
  changed|=(end!=a.end());a.erase(end,a.end());
  if(a.empty())return true;
 }
 return changed;
}
extern "C" int scan(const int* E,int* stats,int* out){
 int dc[11]{},dt[11]{},edge[36]{};U H=0;Dom d;
 array<vector<int>,11> heads,tails;
 fill(stats,stats+4,0);
 for(int k=0;k<h;k++){int i=E[k]/11,j=E[k]%11,b=(i-p)*(p+r)+(j==10&&r?p:j);
  H|=U(1)<<b;edge[b]=k;dc[j]++;dt[i]++;heads[j].push_back(k);tails[i].push_back(k);
 }
 for(int i=0;i<11;i++)if(dc[i]>4+sc||dt[i]>4+st)return 0;
 for(auto &c:cuts){U z=c.bits&H;if(!z||(z&(z-1)))continue;
  bool ok=true;int ac=0,at=0;
  for(int i=0;i<11;i++){
   if(C&(1<<i)){if(c.ci[i]+dc[i]<4){ok=false;break;}ac+=min((int)c.ci[i],4+sc-dc[i]);}
   if(T&(1<<i)){if(c.to[i]+dt[i]<4){ok=false;break;}at+=min((int)c.to[i],4+st-dt[i]);}
  }
  if(ok&&ac>=3*p-l&&at>=3*q-l)d[edge[__builtin_ctzll(z)]].push_back({c.x,c.y});
 }
 stats[0]=100000;for(int k=0;k<h;k++){stats[0]=min(stats[0],(int)d[k].size());stats[1]+=d[k].size();}
 if(!stats[0])return 0;
 bool changed=true;
 while(changed){changed=false;for(int i=0;i<11;i++)for(bool head:{false,true}){
  auto& g=head?heads[i]:tails[i];changed|=revise(d,g,i,head);
  for(int k:g)if(d[k].empty())return 1;
 }}
 stats[2]=100000;
 for(int k=0;k<h;k++){
  stats[2]=min(stats[2],(int)d[k].size());
  for(auto a:d[k]){if(out)out[stats[3]]=(k<<22)|(a.x<<11)|a.y;stats[3]++;}
 }
 return 2;
}
'''
(W/"cut.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(W/"cut.cpp"),"-o",str(W/"cut.so")],check=True)
lib=ctypes.CDLL(str(W/"cut.so")); I=ctypes.c_int
lib.scan.argtypes=[ctypes.POINTER(I)]*3
cache={}
for idx,prof in enumerate(profiles):
    t=time.monotonic();r,p,q,l,h=prof
    key=r,p,q,h
    if key not in cache:cache[key]=forests(prof)
    rows=cache[key]; base=lib.init(*prof); status=Counter();weight=Counter();sizes=[]; audit=[]
    for E,m in rows:
        a=(I*h)(*(11*u+v for u,v in E));s=(I*4)()
        z=lib.scan(a,s,None)
        audit.append((E,m,z,list(s)));status[z]+=1;weight[z]+=m
        if z==2:sizes.append((s[2],s[3]))
    raw=json.dumps(audit,separators=(",",":")).encode()
    (W/f"audit{idx}.json").write_bytes(raw)
    print(idx,"classes/labeled",len(rows),sum(weight.values()),"base",base,
          "status [no individual cut, sibling obstruction, unresolved]",
          [status[i] for i in range(3)],[weight[i] for i in range(3)],
          "surviving median/min/max total-domain",
          (statistics.median(v for _,v in sizes),min(v for _,v in sizes),max(v for _,v in sizes)) if sizes else None,
          "sha256",hashlib.sha256(raw).hexdigest(),"seconds",round(time.monotonic()-t,2),flush=True)
```
