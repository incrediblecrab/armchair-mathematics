```python
from pathlib import Path
import tempfile, subprocess, zlib, base64, itertools
import networkx as nx

# Each run is self-contained; no dependence on the previous working directory.
gen = r'''
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
struct G{
 int n=0;array<U,20>a{};
 void e(int x,int y){assert(x!=y&&!(a[x]>>y&1));a[x]|=1u<<y;a[y]|=1u<<x;}
 void d(int x,int y){a[x]^=1u<<y;a[y]^=1u<<x;}
 int root()const{for(int i=0;i<n;i++)if(pc(a[i])==2)return i;abort();}
 vector<pair<int,int>> es()const{vector<pair<int,int>>r;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1)r.push_back({i,j});return r;}
};
using V=vector<U>;
string canon(const G&g,V c){
 for(;;){bool split=false;
 for(U s:c){V d;for(U t:c){if(!(t&(t-1))){d.push_back(t);continue;}
 U b[4]={};for(U k=t;k;k&=k-1)b[pc(g.a[lo(k)]&s)]|=k&-k;
 for(U x:b)if(x)d.push_back(x);}
 if(d.size()>c.size()){c.swap(d);split=true;break;}}
 if(!split)break;}
 int z=-1,best=99;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&pc(c[i])<best)z=i,best=pc(c[i]);
 if(z<0){string s;for(int i=0;i<g.n;i++){U r=0;for(int j=0;j<i;j++)if(g.a[lo(c[i])]&c[j])r|=1u<<j;s+=char(r);s+=char(r>>8);}return s;}
 U t=c[z],seen=0;string res;
 for(U k=t;k;k&=k-1){U b=k&-k;bool twin=false;for(U h=seen;h;h&=h-1)
 if(!((g.a[lo(b)]^g.a[lo(h)])&~(b|(h&-h)))){twin=true;break;}
 if(twin)continue;seen|=b;V d=c;d[z]=b;d.insert(d.begin()+z+1,t^b);
 string s=canon(g,d);if(res.empty()||s<res)res=move(s);}return res;
}
vector<G> cub[17],pole[17];
void dia(G&g,int a){for(auto [x,y]:vector<pair<int,int>>{{0,1},{0,2},{1,2},{1,3},{2,3}})g.e(a+x,a+y);}
void census(int limit){
 int expect[]={0,0,1,2,5,19,85,509,4060};
 for(int n=4;n<=limit;n++){
 unordered_set<string> keys;
 auto put=[&](G g){U full=(1u<<n)-1;V c;
 if(n%2){U b=1u<<g.root();c={b,full^b};}else c={full};
 if(keys.insert(canon(g,c)).second)(n%2?pole[n]:cub[n]).push_back(g);};
 if(n%2){
 if(n>11)continue;
 for(auto&h:cub[n-1])for(auto [x,y]:h.es()){G g=h;int r=g.n++;g.d(x,y);g.e(x,r);g.e(r,y);put(g);}
 for(auto g:pole[n-2]){int t=g.root(),a=g.n++,b=g.n++,x=lo(g.a[t]),y=lo(g.a[t]^(1u<<x));
 g.d(t,x);g.d(t,y);g.e(t,a);g.e(t,b);g.e(a,b);g.e(a,x);g.e(b,y);put(g);}
 for(auto g:pole[n-4]){int t=g.root(),a=g.n;g.n+=4;dia(g,a);g.e(t,a);put(g);}
 continue;}
 if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.e(i,j);put(g);}
 for(auto&h:cub[n-2]){auto es=h.es();for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
 auto[a,b]=es[i];auto[c,d]=es[j];G g=h;int x=g.n++,y=g.n++;g.d(a,b);g.d(c,d);
 g.e(a,x);g.e(b,x);g.e(c,y);g.e(d,y);g.e(x,y);put(g);}}
 for(int k=5;k<=n/2;k+=2)for(auto&h:pole[k])for(auto&j:pole[n-k]){
 G g=h;g.n=n;for(auto [a,b]:j.es())g.e(k+a,k+b);g.e(h.root(),k+j.root());put(g);}
 if(n>=8&&n%4==0){G g;g.n=n;for(int i=0;i<n;i+=4){dia(g,i);g.e(i+3,(i+4)%n);}put(g);}
 if(n==14){G g;g.n=n;for(int i=2;i<n;i+=4){dia(g,i);g.e(0,i);g.e(1,i+3);}put(g);}
 cout<<"census "<<n<<" "<<cub[n].size()<<endl;assert(int(cub[n].size())==expect[n/2]);}}
'''
prof = r'''
using B=bitset<4913>;
struct S{int c,a,b;};
S state(int t){
 if(t<12)return {t/6,1+(t%6)/3,1+t%3};
 if(t<15)return {2,0,t-11};
 return {3,t-14,0};
}
int enc(int c,int a,int b){return c<2?c*6+(a-1)*3+b-1:c==2?11+b:14+a;}
int idx(int x,int y,int z){return 289*x+17*y+z;}
int nxt[3][4913][2];
void init(){
 for(int i=0;i<4913;i++)for(int j=0;j<3;j++){
 int w=j==0?289:j==1?17:1,t=i/w%17;auto[c,a,b]=state(t);
 nxt[j][i][0]=a>1?i+w*(enc(c,a-1,b)-t):-1;
 nxt[j][i][1]=b>1?i+w*(enc(c,a,b-1)-t):-1;}
}
B closure(B s){
 for(int i=4912;i>=0;i--)if(s[i])for(int j=0;j<3;j++)for(int k:nxt[j][i])if(k>=0)s.set(k);
 return s;
}
struct Pack{U m;array<int,3>d;};
struct Piece{
 G g;int p[3];U full;array<array<U,20>,4> ball{};U nb[3][256]{};
 Piece(const G&base,int del){
 int mp[20],k=0,j=0;g.n=base.n-1;
 for(int i=0;i<base.n;i++)if(i!=del){mp[i]=k++;if(base.a[del]>>i&1)p[j++]=mp[i];}
 assert(j==3);for(auto [a,b]:base.es())if(a!=del&&b!=del)g.e(mp[a],mp[b]);
 full=(1u<<g.n)-1;
 for(int h=0;h<3;h++)for(int m=1;m<256;m++){
 int v=h*8+lo(m);nb[h][m]=nb[h][m&(m-1)]|(v<g.n?g.a[v]:0);}
 for(int i=0;i<g.n;i++){ball[0][i]=1u<<i;for(int r=1;r<=3;r++)
 ball[r][i]=ball[r-1][i]|adj(ball[r-1][i]);}
 }
 U adj(U m)const{return nb[0][m&255]|nb[1][m>>8&255]|nb[2][m>>16];}
 bool connected(){U m=1;for(;;){U q=m|adj(m);if(q==m)return m==full;m=q;}}
 void packs(int r,U m,U can,vector<Pack>&out){
 array<int,3>d;
 for(int j=0;j<3;j++){int a=0;while(a<r&&!(ball[a][p[j]]&m))a++;d[j]=a;}
 out.push_back({m,d});
 while(can){U u=can&-can;can^=u;packs(r,m|u,can&~ball[r][lo(u)],out);}
 }
 B profiles(){
 B s;vector<Pack>cs,ds;packs(2,0,full,cs);packs(3,0,full,ds);
 for(auto&c:cs)for(auto&d:ds){if(c.m&d.m)continue;
 U low=full&~(c.m|d.m),left=low,a=0,flips[3]={};int nf=0;bool ok=true;
 while(left){U f=left&-left,u=f,v=0;bool even=true;
 while(f){U ns=adj(f)&low;if(ns&(even?u:v)){ok=false;break;}
 f=ns&~(u|v);even=!even;if(even)u|=f;else v|=f;}
 if(!ok)break;
 U comp=u|v,ps=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
 if(comp&ps)flips[nf++]=comp;
 a|=u;left&=~comp;}
 if(!ok)continue;
 for(int mask=0;mask<(1<<nf);mask++){U x=a;for(int j=0;j<nf;j++)if(mask>>j&1)x^=flips[j];
 int t[3];for(int j=0;j<3;j++)t[j]=enc(c.d[j]==0?2:d.d[j]==0?3:(x>>p[j]&1?0:1),c.d[j],d.d[j]);
 s.set(idx(t[0],t[1],t[2]));}}
 return s;
 }
};
'''
# Build a reference acceptance mask for the nine bare vertices (P minus 0).
# Both endpoints of each join must be D-free here, so no length-three
# excursion across two joins can create an untested within-side D conflict.
main = r'''
G readg(){G g;cin>>g.n;for(int i=0;i<g.n;i++)cin>>g.a[i];return g;}
int main(){
 init();G pet=readg(),c14=readg(),c18=readg();census(16);
 B ref=Piece(pet,0).profiles(),accept;
 for(int i=0;i<4913;i++)for(int j=0;j<4913;j++)if(ref[j]){
 bool ok=true;for(int w:{1,17,289}){auto x=state(i/w%17),y=state(j/w%17);
 if(x.c==3||y.c==3||x.c==y.c||x.a+y.a<2||x.b+y.b<3){ok=false;break;}}
 if(ok){accept.set(i);break;}}
 B all;all.set();long long count=0,good=0;
 vector<int> perms{0,1,2};int maps[6][4913],nr=0;
 do{for(int i=0;i<4913;i++){int t[]={i/289,i/17%17,i%17};maps[nr][i]=idx(t[perms[0]],t[perms[1]],t[perms[2]]);}nr++;}while(next_permutation(perms.begin(),perms.end()));
 for(int i=0;i<4913;i++)for(auto&m:maps)assert(accept[i]==accept[m[i]]);
 auto proc=[&](const vector<G>&gs,int tag){
 int n=0,f=0;B local;local.set();
 for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 B s=h.profiles();assert(s.any());n++;if((s&accept).any())f++;
 else{cout<<"no D-free single join "<<tag<<"/"<<v<<" :";for(int u=0;u<g.n;u++)cout<<" "<<g.a[u];cout<<endl;}
 if(local.any()){
 B cl=closure(s);
 for(int i=0;i<4913;i++)if(local[i])for(auto&m:maps)if(!cl[m[i]]){local.reset(i);break;}
 }}
 count+=6LL*n;good+=6LL*f;all&=local;
 cout<<"group "<<tag<<" deletions "<<n<<" single-expansion D-free "<<f<<" local/global common profile counts "<<local.count()<<"/"<<all.count()<<endl;
 };
 for(int n=4;n<=16;n+=2)proc(cub[n],n);
 proc(vector<G>{c14,c18},-1);
 cout<<"ordered single expansions "<<count<<" D-free "<<good<<endl;
 cout<<"common downward-closed signatures (base17, most significant port first):";
 for(int i=0;i<4913;i++)if(all[i])cout<<" "<<i;cout<<endl;
}
'''
g=nx.Graph()
for off,edges in [(0,"02 03 04 12 13 16 45 56"),(7,"02 03 04 14 15 16 23 56")]:
    g.add_edges_from((off+int(a),off+int(b)) for a,b in edges.split())
g.add_edges_from(zip((2,3,4,5,6),(9,10,12,11,13)))
h=nx.from_graph6_bytes(b"Qhe@G?????_H?G@WAGOD_AC`?K?")
def row(g):
    return " ".join(map(str,[len(g)]+[sum(1<<j for j in g[i]) for i in range(len(g))]))
data="\n".join(map(row,[nx.petersen_graph(),g,h]))
print("CONTROL INPUT",data,sep="\n",flush=True)
# Compact reusable source in stdout, since sandbox runs may be isolated.
for name,text in [("GEN",gen),("PROF",prof)]:
    print(name,base64.b85encode(zlib.compress(text.encode(),9)).decode(),flush=True)
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"go.cpp").write_text(gen+prof+main)
    subprocess.run(["g++","-std=c++17","-O3","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input=data,text=True,check=True,timeout=275)
```
