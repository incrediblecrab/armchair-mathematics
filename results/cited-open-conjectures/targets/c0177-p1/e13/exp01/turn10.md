```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, itertools as it, time, zlib, base64
from collections import Counter
import networkx as nx

# Pair the sites on the five spokes. Try keeping the two pentagon joins at
# each site low, without restricting the colours at either end of a spoke.
# After eliminating a spoke the four remaining ports interact only via low
# parity and "not dirty at both ends", dirty meaning D in the closed ball.
src=r'''
#include <bits/stdc++.h>
using namespace std; using U=unsigned;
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
using T=array<U,8>;
array<int,3> rec[18],perm[6];int ri[4][4][2];
U ball[4][16],ms[4];int p[3],ord[16],cs[16],nv,stamp,seen[32768];
T ts[6];using Key=array<int,4>;map<T,pair<Key,int>> alltypes;
void init(){int j=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int d=0;d<2;d++)if(a!=b&&((a!=3&&b!=3)||d)){
 ri[a][b][d]=j;rec[j++]={a,b,d};}array<int,3> k{0,1,2};j=0;do{perm[j++]=k;}while(next_permutation(k.begin(),k.end()));}
void dfs(int i){
 if(i<nv){int x=ord[i];U b=1u<<x;for(int c=0;c<4;c++){if(ms[c]&ball[max(1,c)][x])continue;
 ms[c]^=b;cs[x]=c;dfs(i+1);ms[c]^=b;}return;}
 int z[3],key=0;for(int j=0;j<3;j++){int x=p[j];
 z[j]=cs[x]+4*bool(ms[2]&ball[1][x])+8*bool(ms[3]&ball[1][x])+16*bool(ms[3]&ball[2][x]);key=32*key+z[j];}
 if(seen[key]==stamp)return;seen[key]=stamp;
 for(int k=0;k<6;k++){auto [l,r,s]=perm[k];int a=z[s]%4;
 if(z[l]%4!=0||z[r]%4>1)continue;
 for(int b=0;b<4;b++){if(b==a||(b==2&&(z[s]&4))||(b==3&&(z[s]&16)))continue;
 int d=(b==3||bool(z[s]&8)), clean=0;
 if(!(z[l]&8)&&!(b==3&&p[s]==p[l]))clean|=1;
 if(!(z[r]&8)&&!(b==3&&p[s]==p[r]))clean|=2;
 int j=ri[a][b][d];for(int e=0;e<4;e++)if(!(e&~clean))ts[k][4*(z[r]%4)+e]|=1u<<j;
 }}
}
bool profile(const G&g,U all){
 U reach=1u<<p[0];for(;;){U z=reach;for(U q=reach;q;q&=q-1)z|=g.a[lb(q)]&all;if(z==reach)break;reach=z;}
 if(reach!=all)return false;
 for(int i=0;i<g.n;i++){U z=1u<<i;for(int r=1;r<=3;r++){for(U q=z;q;q&=q-1)z|=g.a[lb(q)]&all;ball[r][i]=z;}}
 nv=pc(all);U done=0;for(int i=0;i<nv;i++){int best=-1,x=-1;for(U q=all&~done;q;q&=q-1){int u=lb(q),s=100*pc(done&ball[1][u])+10*pc(done&ball[2][u])+pc(done&ball[3][u]);if(s>best){best=s;x=u;}}ord[i]=x;done|=1u<<x;}
 for(auto&t:ts)t.fill(0);++stamp;dfs(0);return true;}
bool sub(const T&a,const T&b){for(int i=0;i<8;i++)if(a[i]&~b[i])return false;return true;}
int main(){
 gen();init();int count=0;G b;b.n=1;profile(b,1);printf("BARE");for(U x:ts[0])printf(" %u",x);puts("");
 for(int n=4;n<=16;n+=2)for(int id=0;id<int(lib[n].size());id++)for(int v=0;v<n;v++){
 auto&g=lib[n][id].g;U ps=g.a[v];for(int j=0;j<3;j++,ps&=ps-1)p[j]=lb(ps);
 if(!profile(g,((1u<<n)-1)^(1u<<v)))continue;count++;
 for(int k=0;k<6;k++){auto&c=alltypes[ts[k]];if(!c.second)c.first={n,id,v,k};c.second++;}}
 assert(count==72892);vector<T> bysize;for(auto&r:alltypes)bysize.push_back(r.first);
 auto sz=[](const T&t){int a=0;for(U x:t)a+=pc(x);return a;};
 sort(bysize.begin(),bysize.end(),[&](const T&a,const T&b){return sz(a)<sz(b);});
 vector<T> mins;for(auto&t:bysize){bool dom=false;for(auto&m:mins)if(sub(m,t)){dom=true;break;}if(!dom)mins.push_back(t);}
 printf("TOTAL %d %zu %zu\n",count,alltypes.size(),mins.size());
 for(auto&t:mins){auto[n,id,v,k]=alltypes[t].first;printf("R %d %d %d",n,v,k);for(int i=0;i<n;i++)printf(" %u",lib[n][id].g.a[i]);for(U x:t)printf(" %u",x);puts("");}
}
'''
t0=time.monotonic()
with TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve()
    (w/"a.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(w/"a.cpp"),"-o",str(w/"a")],check=True)
    lines=subprocess.check_output([str(w/"a")],text=True,timeout=200).splitlines()
sites=[];refs=[]
for line in lines:
    words=line.split()
    if words[0]=="TOTAL":print("Connected deletions, distinct low-arm tables, nonbare minima:",*words[1:]);continue
    nums=list(map(int,words[1:]))
    if words[0]=="BARE":
        sites.append(tuple(nums));refs.append(("-",0,0));continue
    n,v,k=nums[:3];adj=nums[3:3+n]
    G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from((i,j) for i in G for j in range(i) if adj[i]>>j&1)
    sites.append(tuple(nums[3+n:]));refs.append((nx.to_graph6_bytes(G,header=False).decode().strip(),v,k))
print("Site representative payload (bare then all minima)",
      base64.b85encode(zlib.compress("\n".join(f"{g} {v} {k}" for g,v,k in refs).encode(),9)).decode() if len(refs)<1200 else len(refs))
rec=[(a,b,d) for a,b,d in it.product(range(4),range(4),range(2)) if a!=b and (3 not in (a,b) or d)]
swap=lambda c:c^1 if c<2 else c
from functools import lru_cache
@lru_cache(None)
def mates(mask,flip):
    out=0
    for i,(a,b,d) in enumerate(rec):
        if not (mask>>i)&1:continue
        for j,(x,y,e) in enumerate(rec):
            if (x,y)==((swap(b),swap(a)) if flip else (b,a)) and d+e-(a==3)-(b==3)<=1:out|=1<<j
    return out
# Bit index = 16*(outer right low + 2*inner left low + 4*inner right low)
# + required-clean mask in (outer left,right,inner left,right) order;
# outer left low is normalized to zero.
import numpy as np
Q=np.array(sites,dtype=np.uint32)
pair={}
for i,a in enumerate(sites):
    cols=[]
    for code in range(8):
        x,u,v=code&1,(code>>1)&1,code>>2
        for c in range(16):
            cols.append((Q[:,4*(u^v)+(c>>2)]&mates(a[4*x+(c&3)],u))!=0)
    packed=np.packbits(np.column_stack(cols),axis=1,bitorder="little")
    for j,row in enumerate(packed):
        z=int.from_bytes(row.tobytes(),"little")
        d=pair.setdefault(z,[0,0,0,None]);d[(i!=0)+(j!=0)]+=1
        if d[3] is None:d[3]=(i,j)
def minima(ts):
    ms=[]
    for a in sorted(ts,key=int.bit_count):
        if not any(m&a==m for m in ms):ms.append(a)
    return ms
for j in range(3):
    fam={z for z,d in pair.items() if d[j]}
    ms=minima(fam)
    print("Nonbare sites in a spoke block",j,"distinct tables",len(fam),"minimal",len(ms),
          "minima sizes",sorted(Counter(x.bit_count() for x in ms).items()),
          "empty blocks",pair.get(0,[0]*3)[j])
    if len(ms)<=160:
        print("Minimal pair tables (little-endian 16 bytes each):",
              base64.b85encode(zlib.compress(b"".join(z.to_bytes(16,"little") for z in ms),9)).decode())
        print("Prototype index pairs:",[pair[z][3] for z in ms])
print("seconds",round(time.monotonic()-t0,2))
```
