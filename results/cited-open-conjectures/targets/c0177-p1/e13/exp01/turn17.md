```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from collections import Counter
import itertools as it, math, subprocess, time
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start=time.monotonic()
src=r'''
#include <bits/stdc++.h>
using namespace std;using U=unsigned;
int pc(U x){return __builtin_popcount(x);}int lb(U x){return __builtin_ctz(x);}
struct G{int n=0;array<U,16>a{};
 void f(int i,int j){a[i]^=1u<<j;a[j]^=1u<<i;}
 vector<pair<int,int>> edges()const{vector<pair<int,int>> e;for(int i=0;i<n;i++)for(U q=a[i]&~((2u<<i)-1);q;q&=q-1)e.emplace_back(i,lb(q));return e;}};
using K=array<uint64_t,16>;struct Node{G g;K k;};vector<Node> lib[17];
unordered_map<uint64_t,vector<int>> buckets[17];
bool iso(const G&g,const G&h,array<U,16> c,U left){
 if(!left)return true;int x=-1,m=32;for(U q=left;q;q&=q-1){int i=lb(q);if(pc(c[i])<m)m=pc(c[x=i]);}
 left^=1u<<x;for(U q=c[x];q;q&=q-1){int y=lb(q);auto d=c;bool ok=true;
 for(U b=left;b;b&=b-1){int i=lb(b);d[i]&=(g.a[x]>>i&1)?h.a[y]:~(h.a[y]|(1u<<y));if(!d[i]){ok=false;break;}}
 if(ok&&iso(g,h,d,left))return true;}return false;}
void add(const G&g){
 K k{},s;uint64_t mul=1099511628211ULL;
 for(int i=0;i<g.n;i++){U seen=1u<<i,layer=seen;uint64_t h=1;
 while(layer){U nx=0;int a=0,b=0;for(U q=layer;q;q&=q-1){U t=g.a[lb(q)];nx|=t;a+=pc(t&layer);b+=pc(t&(seen^layer));}
 h=(h^(pc(layer)+32*a+2048*b))*mul;layer=nx&~seen;seen|=layer;}if(pc(seen)!=g.n)return;k[i]=h;}
 s=k;sort(s.begin(),s.begin()+g.n);uint64_t h=0;for(int i=0;i<g.n;i++)h=(h^s[i])*mul;
 auto&ids=buckets[g.n][h];auto&l=lib[g.n];for(int id:ids){auto&t=l[id];array<U,16> c{};
 for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++)if(k[i]==t.k[j])c[i]|=1u<<j;
 if(iso(g,t.g,c,(1u<<g.n)-1))return;}ids.push_back(l.size());l.push_back({g,k});}
void gen(){
 G g;g.n=4;for(int i=0;i<4;i++)g.a[i]=15^(1u<<i);add(g);
 int target[]={0,0,1,2,5,19,85,509,4060};
 for(int n=6;n<=16;n+=2){
 for(auto&t:lib[n-2]){auto e=t.g.edges();for(int i=0;i<int(e.size());i++)for(int j=0;j<i;j++){
 auto[a,b]=e[i];auto[c,d]=e[j];G z=t.g;z.n=n;int x=n-2,y=n-1;
 z.f(a,b);z.f(c,d);z.f(a,x);z.f(b,x);z.f(c,y);z.f(d,y);z.f(x,y);add(z);}}
 for(auto&t:lib[n-4])for(auto[a,b]:t.g.edges()){
 G z=t.g;z.n=n;int x=n-4,y=n-3,k=n-2,v=n-1;z.f(a,b);z.f(a,x);z.f(x,y);z.f(x,k);z.f(y,k);z.f(y,v);z.f(k,v);z.f(v,b);add(z);}
 for(int j=0;j<int(lib[n].size())&&int(lib[n].size())<target[n/2];j++){G z=lib[n][j].g;auto e=z.edges();
 for(int i=0;i<int(e.size());i++)for(int k=0;k<i;k++){auto[a,b]=e[i];auto[c,d]=e[k];
 if(a==c||a==d||b==c||b==d)continue;for(int r=0;r<2;r++,swap(c,d)){if(z.a[a]>>c&1||z.a[b]>>d&1)continue;
 G f=z;f.f(a,b);f.f(c,d);f.f(a,c);f.f(b,d);add(f);}}}assert(int(lib[n].size())==target[n/2]);}}
using T=array<uint64_t,41>;
map<T,int> mult;U ball[4][16],ms[4],tab[24][24];
int p[3],ord[16],cs[16],nv,stamp,seen[32768],plen[3][3];
void dfs(int i){
 if(i<nv){int x=ord[i];U b=1u<<x;for(int c=0;c<4;c++){if(ms[c]&ball[max(1,c)][x])continue;
 ms[c]^=b;cs[x]=c;dfs(i+1);ms[c]^=b;}return;}
 int key=0,dd[3],a[3];for(int j=0;j<3;j++){int u=p[j];a[j]=cs[u];
 int c=a[j]==2?0:(ms[2]&ball[1][u])?1:2,d=a[j]==3?0:(ms[3]&ball[1][u])?1:(ms[3]&ball[2][u])?2:3;
 dd[j]=4*c+d;int z=a[j]+4*bool(ms[2]&ball[1][u])+8*bool(ms[3]&ball[1][u])+16*bool(ms[3]&ball[2][u]);key=32*key+z;}
 if(seen[key]==stamp)return;seen[key]=stamp;
 U z=0;for(int l=0;l<=1;l++)if(a[2]>=2||a[2]==l)z|=1u<<(12*l+dd[2]);
 for(int l=0;l<=1;l++)if(a[0]>=2||a[0]==l)for(int r=0;r<=1;r++)if(a[1]>=2||a[1]==r)tab[12*l+dd[0]][12*r+dd[1]]|=z;}
int c(int a){return a%12/4;}int d(int a){return a%4;}
bool ok(int i,int j,int a,int b){int l=plen[i][j];return c(a)+c(b)<=3+l&&d(a)+d(b)<=4+l;}
bool profile(const G&g,U all,T&out){
 U reach=1u<<p[0];for(;;){U z=reach;for(U q=reach;q;q&=q-1)z|=g.a[lb(q)]&all;if(z==reach)break;reach=z;}
 if(reach!=all)return false;
 for(int i=0;i<g.n;i++){U z=1u<<i;for(int r=1;r<=3;r++){for(U q=z;q;q&=q-1)z|=g.a[lb(q)]&all;ball[r][i]=z;}}
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)plen[i][j]=p[i]==p[j]?0:(g.a[p[i]]>>p[j]&1)?1:2;
 nv=pc(all);U done=0;for(int i=0;i<nv;i++){int best=-1,x=-1;for(U q=all&~done;q;q&=q-1){int u=lb(q),s=100*pc(done&ball[1][u])+10*pc(done&ball[2][u])+pc(done&ball[3][u]);if(s>best){best=s;x=u;}}ord[i]=x;done|=1u<<x;}
 memset(tab,0,sizeof(tab));++stamp;dfs(0);U tmp[24][24]={};
 for(int i=23;i>=0;i--)for(int j=23;j>=0;j--){
 U z=tab[i][j];if(d(i)<3)z|=tab[i+1][j];if(c(i)<2)z|=tab[i+4][j];if(d(j)<3)z|=tab[i][j+1];if(c(j)<2)z|=tab[i][j+4];
 U y=z;for(int q=0;q<3;q++)y|=(y&0xeeeeee)>>1;for(int q=0;q<2;q++)y|=(y&0xff0ff0)>>4;tab[i][j]=y;
 if(ok(0,1,i,j))for(U b=y;b;b&=b-1){int k=lb(b);if(ok(0,2,i,k)&&ok(1,2,j,k))tmp[i][j]|=1u<<k;}}
 out.fill(0);int ix=0;for(int i=0;i<24;i++)for(int j=i;j<24;j++)for(int k=j;k<24;k++,ix++){
 if((tmp[i][j]>>k)&(tmp[j][i]>>k)&(tmp[i][k]>>j)&(tmp[k][i]>>j)&(tmp[j][k]>>i)&(tmp[k][j]>>i)&1)
 out[ix/64]|=1ULL<<(ix%64);}
 assert(ix==2600);return true;}
void wr(const T&t,int n){printf("%d ",n);for(auto x:t)printf("%016llx",(unsigned long long)x);puts("");}
int main(){gen();T t;G b;b.n=1;profile(b,1,t);wr(t,0);
 for(int n=4;n<=16;n+=2)for(auto&h:lib[n])for(int v=0;v<n;v++){U q=h.g.a[v];for(int i=0;i<3;i++,q&=q-1)p[i]=lb(q);
 if(profile(h.g,((1u<<n)-1)^(1u<<v),t))mult[t]++;}
 for(auto&[s,n]:mult)wr(s,n);}
'''
with TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve();(w/"a.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(w/"a.cpp"),"-o",str(w/"a")],check=True)
    lines=subprocess.check_output([str(w/"a")],text=True,timeout=140).splitlines()
def decode(h):return sum(int(h[i:i+16],16)<<(4*i) for i in range(0,len(h),16))
tables=[];weights=[]
for l in lines:
    n,h=l.split()
    if int(n):tables.append(decode(h));weights.append(int(n))
    else:bare=decode(h)
assert sum(weights)==72892 and len(tables)==36283
weights=np.asarray(weights,dtype=np.int32)
trip=list(it.combinations_with_replacement(range(24),3))
idx={r:j for j,r in enumerate(trip)}
lookup=np.array([idx[tuple(sorted(r))] for r in it.product(range(24),repeat=3)]).reshape(24,24,24)
def cube(t):
    return np.unpackbits(np.frombuffer(t.to_bytes(325,"little"),dtype=np.uint8),bitorder="little")[lookup]
def minimal(ts):
    ms=[]
    for a in sorted(set(ts),key=int.bit_count):
        if not any(a&b==b for b in ms):ms.append(a)
    return ms
ms=minimal(tables)
assert len(ms)==262 and cube(bare).sum()==1908
# Matrix membership is indexed by (unordered triple, symmetric table).
M=np.unpackbits(np.frombuffer(b"".join(t.to_bytes(325,"little") for t in tables),dtype=np.uint8).reshape(-1,325),
                axis=1,bitorder="little").T.copy()
frequencies=M@weights
P=nx.petersen_graph();N=[sorted(P[u]) for u in range(10)]
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
def orb(m):return {sum(1<<p[u] for u in range(10) if m>>u&1) for p in aut}
masks=[m for m in range(1023,0,-1) if m.bit_count()>=5 and m==min(orb(m))]
# Precompile features. SAT guards are not retained once a query finishes.
E={};inv=[];cnf=[];nv=0
for u,v in P.edges:
    l=nv+1;c=[nv+2,nv+3];d=[nv+4,nv+5,nv+6];nv+=6
    for ls in (c,d):
        for i in range(1,len(ls)):cnf.append([-ls[i],ls[i-1]])
    E[u,v]=l,c,d;E[v,u]=-l,[-x for x in c[::-1]],[-x for x in d[::-1]]
@lru_cache(maxsize=1024)
def forbidden(t):
    x=1-cube(t).reshape(2,3,4,2,3,4,2,3,4);y=x.copy()
    for i in (1,2,4,5,7,8):
        s=[slice(None)]*9;q=s.copy();s[i]=slice(1,None);q[i]=slice(None,-1)
        y[tuple(s)]&=1-x[tuple(q)]
    return np.flatnonzero(y.ravel())
raw=list(it.product(range(24),repeat=3))
site_cl=[]
for v in range(10):
    ls=[]
    for row in raw:
        cl=[]
        for u,r in zip(N[v],row):
            l,c,d=E[v,u];cl.append(-l if r>=12 else l)
            a,b=divmod(r%12,4)
            if a:cl.append(-c[a-1])
            if b:cl.append(-d[b-1])
        ls.append(cl)
    site_cl.append(ls)
def check(mask,t):
    f=forbidden(t);b=forbidden(bare)
    with Solver(name="m22",bootstrap_with=cnf) as W:
        for v in range(10):
            W.append_formula([site_cl[v][i] for i in (f if mask>>v&1 else b)])
        if not W.solve():return None
        m=set(W.get_model());words=[]
        for v in range(10):
            q=[]
            for u in N[v]:
                l,c,d=E[v,u];q.append(12*(l in m)+4*sum(x in m for x in c)+sum(x in m for x in d))
            k=idx[tuple(sorted(q))]
            assert (t if mask>>v&1 else bare)>>k&1
            if mask>>v&1:words.append(k)
        return words
assert check(1023,bare) is None
print("Census complete. Starting all expansion masks of sizes 5–10.",flush=True)
ix=sorted(range(len(tables)),key=lambda i:tables[i].bit_count())
msset=set(ms);ix.sort(key=lambda i:tables[i] not in msset)
results=[]
for mask in masks:
    if time.monotonic()-start>257:break
    covered=np.zeros(len(tables),bool);failed=[];bad=0;queries=0;best=(0,(),())
    for i in ix:
        if covered[i]:continue
        t=tables[i]
        if any(t&r==t for r in failed):
            bad+=int(weights[i]);continue
        if time.monotonic()-start>265:break
        q=check(mask,t);queries+=1
        if q is None:
            bad+=int(weights[i]);failed.append(t)
        else:
            passed=np.logical_and.reduce(M[np.unique(q)],axis=0)
            assert passed[i];covered|=passed
            coords=tuple(int(6*frequencies[k]) for k in q)
            box=(math.prod(coords),coords,tuple(q))
            if box[0]>best[0]:best=box
    total=int(weights[covered].sum())
    results.append((mask,len(orb(mask)),total,bad,72892-total-bad,queries))
    print("mask/orbit/orientation-independent homogeneous successes/filter failures/unfinished/SAT queries",results[-1],flush=True)
    if mask==1023:
        print("Largest verified ten-site Cartesian product:",best,
              "records indexed lexicographically among sorted triples 0..23",flush=True)
print("Time",round(time.monotonic()-start,1))
```
