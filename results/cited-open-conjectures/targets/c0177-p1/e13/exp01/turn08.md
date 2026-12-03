```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, itertools as it, json, shutil, subprocess, time, zlib
from collections import Counter
import networkx as nx

print("Local quantified solvers:", {x: shutil.which(x) for x in ("depqbf","caqe","cadet","quabs","qute")})
# Transfer the 410 representative deletions between isolated runs, not their tables.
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
constexpr int M=17,L=M*M*M,NW=(L+63)/64;using T=array<uint64_t,NW>;
struct E{int a,c,d;};vector<E> env;
int ep[6][L];U compat[32],extD;int seen[32768],stamp,ord[16],p[3],col[16],nv;
U ball[4][16],ms[4];T tab,allowed;int adj;
void bit(T&t,int i){t[i/64]|=1ULL<<(i%64);}
void init(){
 for(int a=0;a<4;a++)for(int c=0;c<=1;c++)for(int d=0;d<=3;d++)if((a==3)==(d==0)&&(a!=2||c))env.push_back({a,c,d});
 assert(env.size()==M);for(int i=0;i<M;i++)if(env[i].a==3)extD|=1u<<i;
 for(int z=0;z<32;z++)for(int i=0;i<M;i++){
 auto[b,c,d]=env[i];int a=z%4;
 if(a==b||(a==2&&c)||(b==2&&(z&4))||(a==3&&d<3)||(b==3&&(z&16))||((z&8)&&d<=1))continue;
 compat[z]|=1u<<i;}
 array<int,3> o{0,1,2};int j=0;do{for(int k=0;k<L;k++){int r[]={k/(M*M),k/M%M,k%M};ep[j][k]=(r[o[0]]*M+r[o[1]])*M+r[o[2]];}j++;}while(next_permutation(o.begin(),o.end()));}
void dfs(int i){
 if(i<nv){int x=ord[i];U b=1u<<x;for(int c=0;c<4;c++){
 if(ms[c]&ball[max(1,c)][x])continue;ms[c]^=b;col[x]=c;dfs(i+1);ms[c]^=b;}return;}
 int z[3];for(int j=0;j<3;j++){int x=p[j];z[j]=col[x]+4*bool(ms[2]&ball[1][x])+8*bool(ms[3]&ball[1][x])+16*bool(ms[3]&ball[2][x]);}
 int k=z[0]+32*z[1]+1024*z[2];if(seen[k]==stamp)return;seen[k]=stamp;
 for(U q=compat[z[0]];q;q&=q-1){int a=lb(q);bool da=env[a].a==3;
 U b1=compat[z[1]],b2=compat[z[2]];if(da&&(adj&1))b1&=~extD;if(da&&(adj&2))b2&=~extD;
 for(;b1;b1&=b1-1){int b=lb(b1);U rest=b2;if(env[b].a==3&&(adj&4))rest&=~extD;
 int start=(a*M+b)*M;tab[start/64]|=(uint64_t)rest<<(start%64);if(start%64>64-M)tab[start/64+1]|=rest>>(64-start%64);}}}
bool solvepiece(const G&g,U all){
 U reach=1u<<p[0];for(;;){U z=reach;for(U q=reach;q;q&=q-1)z|=g.a[lb(q)]&all;if(z==reach)break;reach=z;}
 if(reach!=all)return false;
 for(int i=0;i<g.n;i++){U z=1u<<i;for(int r=1;r<=3;r++){for(U q=z;q;q&=q-1)z|=g.a[lb(q)]&all;ball[r][i]=z;}}
 adj=0;int h=0;bool repeat=false;for(int i=0;i<3;i++)for(int j=i+1;j<3;j++,h++){
 if(g.a[p[i]]>>p[j]&1)adj|=1<<h;if(p[i]==p[j])repeat=true;}
 nv=pc(all);U done=0;for(int i=0;i<nv;i++){int best=-1,x=-1;for(U q=all&~done;q;q&=q-1){int u=lb(q),s=100*pc(done&ball[1][u])+10*pc(done&ball[2][u])+pc(done&ball[3][u]);if(s>best){best=s;x=u;}}ord[i]=x;done|=1u<<x;}
 tab.fill(0);++stamp;dfs(0);
 if(repeat){for(int k=0;k<L;k++){int r[]={k/(M*M),k/M%M,k%M};for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(p[i]==p[j]){
 auto x=env[r[i]],y=env[r[j]];if((x.a==2&&y.a==2)||x.d+y.d<=1)tab[k/64]&=~(1ULL<<(k%64));}}}return true;}
bool sub(const T&a,const T&b){for(int i=0;i<NW;i++)if(a[i]&~b[i])return false;return true;}
struct Row{T t;array<int,3> rep;};vector<Row> mins,wedge;
T reorder(const T&t,int k){T z{};for(int w=0;w<NW;w++)for(uint64_t a=t[w];a;a&=a-1)bit(z,ep[k][64*w+__builtin_ctzll(a)]);return z;}
void ins(vector<Row>&l,array<int,3> key){for(auto&r:l)if(sub(r.t,tab))return;
 for(int k=0;k<6;k++){T z=reorder(tab,k);bool dom=false;for(auto&r:l)if(sub(r.t,z)){dom=true;break;}if(dom)continue;
 l.erase(remove_if(l.begin(),l.end(),[&](const Row&r){return sub(z,r.t);}),l.end());l.push_back({z,key});}}
int main(){
 gen();init();vector<T> ys;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
 G g;g.n=1;int len[]={a,b,c};for(int j=0;j<3;j++){p[j]=0;for(int i=0;i<len[j];i++){int x=g.n++;g.f(p[j],x);p[j]=x;}}
 solvepiece(g,(1u<<g.n)-1);ys.push_back(tab);}
 vector<T> full;T tri;int count=0;
 for(int n=4;n<=16;n+=2)for(int id=0;id<int(lib[n].size());id++)for(int v=0;v<n;v++){
 auto&g=lib[n][id].g;U ps=g.a[v];for(int j=0;j<3;j++,ps&=ps-1)p[j]=lb(ps);
 if(!solvepiece(g,((1u<<n)-1)^(1u<<v)))continue;count++;
 if(n==4)tri=tab;full.push_back(tab);ins(mins,{n,id,v});if(pc(adj)==2)ins(wedge,{n,id,v});}
 assert(count==72892&&mins.size()==1919);
 map<int,int> hist;int wedges=0,allY=0,some=0,just=0;T bare=ys[0];
 for(auto&t:full){int m=0;if(sub(bare,t))m|=1;if(sub(tri,t))m|=2;
 for(auto&r:wedge)if(sub(r.t,t)){m|=4;break;}
 for(int j=1;j<int(ys.size());j++)if(sub(ys[j],t)){m|=8;break;}
 hist[m]++;wedges+=!!(m&7);allY+=!!(m&9);some+=!!m;just+=!!(m&6);}
 printf("connected %d actual wedge minimal types %zu reduces to bare/tri/wedge %d, to Y %d, either %d, to tri/wedge %d\n",count,wedge.size(),wedges,allY,some,just);
 for(auto[m,n]:hist)printf("mask %d %d\n",m,n);
 map<array<int,3>,int> reps;for(auto&r:mins)reps[r.rep]++;
 for(auto[key,m]:reps){auto[n,id,v]=key;printf("R %d %d %d",m,n,v);for(int i=0;i<n;i++)printf(" %u",lib[n][id].g.a[i]);puts("");}
}
'''
t=time.monotonic()
with TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve()
    (w/"ctx.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(w/"ctx.cpp"),"-o",str(w/"ctx")],check=True)
    lines=subprocess.check_output([str(w/"ctx")],text=True,timeout=265).splitlines()
reps=[]
for line in lines:
    if line.startswith("R "):
        m,n,v,*adj=map(int,line.split()[1:])
        G=nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from((i,j) for i in range(n) for j in range(i) if adj[i]>>j&1)
        reps.append((nx.to_graph6_bytes(G,header=False).decode().strip(),v))
    else: print(line)
# Keep one graph6 per base, with a bitmask of its representative deletions.
group={}
for g,v in reps:group[g]=group.get(g,0)|(1<<v)
payload="\n".join(g+" "+format(mask,"x") for g,mask in sorted(group.items()))
print("Rep count",len(reps),"bases",len(group),"compressed graph6 and hex masks:")
print(base64.b85encode(zlib.compress(payload.encode(),9)).decode())
print("seconds",round(time.monotonic()-t,2))
```
