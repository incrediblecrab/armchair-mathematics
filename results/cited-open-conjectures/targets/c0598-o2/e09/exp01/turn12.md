```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Target the one missing degree-seven order-15 core. Cover two-vertex
# replacements, including through nonresistant or disconnected intermediates.
# For fixed B, both added vertices must have P6-free one-vertex traces on B.
seeds=r"""I@OZCMgs?
K?CaZaLkeg\?
K?LRC^ples\_
KBj?~?BHIPqF
K?CaZaLkeg\@
K@OZLVQjMi^?
LsCO`KiJALhYRW
L?CPHPDQd`yWz?
L@OZ?KhS\[ys}O
L@Oi`TS`{r[p}C
L@OXYhbeLQyQxB
L??XQdcm]t\g|_
L?ChaTS`~o|S|O
MKN???@?gE@~S}g}?
MBj@IQOHYTqZFwww?
M??GhLXYbgRJiilK?
M?TclOTIaFpe{B{K?
M??GiqWYjhTXlSxw?
M??GaMXYjhTXlS~_?
M?CaYiLdbPuXyS{g?
M??HiidpbpvIugyo?
M??GjMepbpvIuW~_?
M?KqIPRWsirQhXii?
M?CaYhg[CZquiskw?
M?CPHPDQdivSs{zK?
M?CPHPDQcfte|S}g?
M??G`SsXdow|u[~_?
M_C_X`L[cmTWtLyM?
M@Q?wxdXdQtSsTsi?
M@Q?x\UX[otDsQw`_
M@Q?xXTXcqtSsTwi?
M?Ca?\pdlTYhyS~_?
M??GbLwhlqWtuS~_?
M?CGjLwhlqWtuS~_?
MG??WgWg}w|k|g}o?
M?C_X`BTBOOZdIiK?
M?CaC?NKqiTPrC{G?
M?CaC?NTRQQpic{w?
MK??GPRVDEtcNoro_
M???WgWXLQyRww~??
MK??GTThQstSNOr__
MK??GPRVDEtcNoro?
N??XP`F]CNvEuozO]o?
NK??AlYVDLtYjWN_XoG
N?LR?\o_\kzQzCbw]K?
NBj@HGcQYTHWcZclQZ?
N?CPITkjU[ULsk|O^O?
N?]uf?N{?@aHGbPBp@w""".splitlines()
src=r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <vector>
using namespace std;using U=uint32_t;using G=vector<U>;
int pc(U x){return __builtin_popcount(x);}int ix(U x){return __builtin_ctz(x);}
#define E(i,S) for(U f##i=(S);f##i;f##i&=f##i-1)for(int i=ix(f##i),o##i=1;o##i;o##i=0)
U F(int n){return (1u<<n)-1;}
G add(G a,U x){U b=1u<<a.size();E(i,x)a[i]|=b;a.push_back(x);return a;}
G del(const G&a,int i){G b;for(int j=0;j<(int)a.size();j++)if(i!=j)b.push_back((a[j]&F(i))|((a[j]>>(i+1))<<i));return b;}
U comp(const G&a,U s){U f=s&-s,c=0;while(f){c|=f;U z=0;E(i,f)z|=a[i];f=z&s&~c;}return c;}
int deg(const G&a){int d=0;for(U s:a)d=max(d,pc(s));return d;}
bool must(const G&a,U&on,U&off){for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)a.size();j++)if(i!=j&&!(a[i]&~(a[j]|1u<<j))){on|=1u<<i;off|=1u<<j;if(on&off)return false;}return true;}
bool fold(const G&a){U on=0,off=0;must(a,on,off);return on;}
bool dfs(const G&a,int i,U u,int k){U z=a[i]&u;if(k==1)return z;E(j,z)if(dfs(a,j,u&~a[i],k-1))return true;return false;}
bool path(const G&a){for(int i=0;i<(int)a.size();i++)if(dfs(a,i,F(a.size())^(1u<<i),5))return true;return false;}
bool res(const G&a,U r){
 int n=a.size();U N[25],s[25][25],b[25][25],t[25][25];
 for(int i=0;i<n;i++)N[i]=a[i]|(1u<<i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(s[i][j]=r&~(N[i]|N[j])))return false;
 for(;;){for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];E(k,s[i][j])z|=a[k];b[i][j]=b[j][i]=z;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){U z=F(n);E(k,N[i])z&=b[k][j];t[i][j]=z;}
 bool ch=false;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];E(k,N[j])z&=t[i][k];if(!z)return false;ch|=s[i][j]!=z;s[j][i]=s[i][j]=z;}if(!ch)return true;}
}
void cr(const G&a,G c,G&best){
 for(size_t p=0;p<c.size();p++){G d;bool ch=false;for(U s:c){if(!(s&(s-1))){d.push_back(s);continue;}U buck[25]={};
 E(i,s)buck[pc(a[i]&c[p])]|=1u<<i;int k=0;for(U z:buck)if(z){k++;d.push_back(z);}ch|=k>1;}if(ch){c.swap(d);p=size_t(-1);}}
 int q=-1;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&(q<0||pc(c[i])<pc(c[q])))q=i;
 if(q<0){G v(c.size());for(int i=0;i<(int)c.size();i++)for(int j=0;j<(int)c.size();j++)if(a[ix(c[i])]&c[j])v[i]|=1u<<j;
 if(best.empty()||v<best)best.swap(v);return;}
 U seen=0,s=c[q];E(i,s){bool skip=false;E(j,seen)if(!((a[i]^a[j])&~((1u<<i)|(1u<<j)))){skip=true;break;}
 if(skip)continue;U b=1u<<i;seen|=b;G d=c;d[q]=b;d.insert(d.begin()+q+1,s^b);cr(a,d,best);}
}
G can(const G&a){G b;cr(a,{F(a.size())},b);return b;}
string g6(const G&a){string s(1,char(63+a.size()));int b=0,k=0;for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++){b=2*b+bool(a[j]&(1u<<i));if(++k==6){s+=char(63+b);b=k=0;}}if(k)s+=char(63+(b<<(6-k)));return s;}
G ext(const G&a,int d){
 int n=a.size();U f=F(n),hi=f>>6,usable=f;
 for(int i=0;i<n;i++)if(pc(a[i])>=d)usable&=~(1u<<i);
 vector<uint64_t>ok(hi+1,~uint64_t(0));static uint64_t bit[6];static bool init=false;
 if(!init){for(int i=0;i<6;i++)for(int j=0;j<64;j++)if(j&(1<<i))bit[i]|=uint64_t(1)<<j;init=true;}
 auto ban=[&](U t,U p){uint64_t m=~uint64_t(0);E(j,t&63)m&=p&(1u<<j)?bit[j]:~bit[j];
 U free=hi&~(t>>6);for(U h=free;;h=(h-1)&free){ok[h|(p>>6)]&=~m;if(!h)break;}};
 for(U t=31;t<=f;){U s=t,lo=t&-t,v=t+lo;t=v+(((v^t)/lo)>>2);
 U e=0;bool bad=false;E(i,s){int k=pc(a[i]&s);if(k>2){bad=true;break;}if(k<2)e|=1u<<i;}
 if(bad||!e)continue;
 U h=e&-e,c=0;while(h){c|=h;U z=0;E(i,h)z|=a[i];h=z&s&~c;}
 if(c==s){E(i,e)ban(s,1u<<i);continue;}
 U r=s^c;if(!(e&r)||comp(a,r)!=r)continue;
 E(i,c&e)E(j,r&e)ban(s,(1u<<i)|(1u<<j));}
 G ans;for(U x=usable;x;x=(x-1)&usable)if(pc(x)<=d&&(ok[x>>6]&(uint64_t(1)<<(x&63))))ans.push_back(x);return ans;
}
G make(const G&a,const G&m){G b=add(a,0);for(U x:m)b=add(b,x|(1u<<a.size()));return b;}
void exits(const G&a,int d){
 U f=F(a.size());G m;int single=0,off=0,trip=0,alive=0;
 for(U x:ext(a,d))if(pc(x)<d){G b=make(a,{x});if(!path(b)){single++;if(res(b,f))m.push_back(x);}}
 int n=m.size();vector<vector<int>>edge(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
 G b=make(a,{m[i],m[j]});if(deg(b)<=d&&!path(b)){edge[i][j]=edge[j][i]=1;off++;}}
 for(int w=0;w<n;w++){vector<pair<U,U>>T;
 for(int y=0;y<n;y++)if(edge[w][y])for(int z=0;z<=y;z++)if(edge[w][z]&&edge[y][z]){
 G b=make(a,{m[w],m[y],m[z]});if(deg(b)<=d&&!path(b)){T.emplace_back(m[y],m[z]);trip++;}}
 for(U rem=f^m[w];rem;){U c=comp(a,rem);rem^=c;bool ok=true;
 E(i,m[w]){if(!(c&a[i]))continue;bool has=false;for(U rr=c&~a[i];rr&&!has;){U q=comp(a,rr);rr^=q;
 for(auto [y,z]:T)if((y&q)&&(z&q)&&!((y|z)&(1u<<i))){has=true;break;}}
 if(!has){ok=false;break;}}if(ok){alive++;break;}}}
 cout<<" exit-counts(single,hard,nonedge,triple,survivor)="<<single<<","<<n<<","<<off<<","<<trip<<","<<alive;
}
using Clock=chrono::steady_clock;
int main(){
 map<int,set<G>>K;int h;while(cin>>h){G a(h);for(U&z:a)cin>>z;K[h].insert(can(a));}
 for(int n=14;n>10;n--)for(const G&a:K[n])for(int i=0;i<n;i++){G b=del(a,i);if(comp(b,F(n-1))==F(n-1)&&res(b,F(n-1)))K[n-1].insert(can(b));}
 for(int n=11;n<=15;n++)for(const G&a:K[n-1])for(U x:ext(a,7)){G b=add(a,x);if(res(b,F(n)))K[n].insert(can(b));}
 auto&p=K[15];cout<<"starting order15 "<<p.size()<<endl;
 auto end=Clock::now()+chrono::seconds(261);
 auto accept=[&](const G&a){
 if(deg(a)!=7||fold(a)||comp(a,F(15))!=F(15)||path(a)||!res(a,F(15)))return;
 G v=can(a);if(p.insert(v).second){cout<<"NEW15 "<<g6(v);exits(v,8);cout<<endl;}};
 vector<G>parents(p.begin(),p.end());
 mt19937 rng(1204);shuffle(parents.begin(),parents.end(),rng);
 stable_sort(parents.begin(),parents.end(),[](auto&a,auto&b){return fold(a)<fold(b);});
 // Try nearby *whole cores*, without constraining intermediate graphs.
 vector<pair<int,int>>edges;for(int i=0;i<15;i++)for(int j=0;j<i;j++)edges.emplace_back(i,j);
 auto flip=[&](G&a,int z){auto [i,j]=edges[z];a[i]^=1u<<j;a[j]^=1u<<i;};
 for(int rad=2;rad<=3&&p.size()<3004;rad++)for(G a:parents){
 if(fold(a)||p.size()==3004)break;
 for(int i=0;i<105;i++){flip(a,i);for(int j=0;j<i;j++){flip(a,j);
 if(rad==2)accept(a);else for(int k=0;k<j;k++){flip(a,k);accept(a);flip(a,k);}
 flip(a,j);}flip(a,i);}
 }
 cout<<"after whole-core edge search "<<p.size()<<endl;
 set<G>base,seen14;long long cand=0,depth=0;
 auto search=[&](const G&b){
 if(p.size()==3004||!base.insert(can(b)).second)return;
 U f=F(13);G masks=ext(b,7);masks.push_back(0);
 for(U x:masks){
 G a=add(b,x);U on=0,off=0;
 if(!must(a,on,off)||!seen14.insert(can(a)).second)continue;
 U sat=0;for(int i=0;i<14;i++)if(pc(a[i])>=7)sat|=1u<<i;
 for(U y:masks)for(int e=0;e<2;e++){
 U z=y|(U(e)<<13);if(!z||(z&on)!=on||(z&(off|sat))||pc(z)>7)continue;
 bool foldnew=false;for(int j=0;j<14;j++)if(!(z&~(a[j]|1u<<j))||!(a[j]&~z)){foldnew=true;break;}
 if(foldnew)continue;
 // Require the final new vertex not to fold either way; old pairs
 // were handled by on/off. Swapping the two new vertices is NOT
 // pruned, since the isomorphism cache is on the intermediate graph.
 cand++;accept(add(a,z));if(p.size()==3004)return;
 }}
 };
 for(auto&a:K[13])search(a);
 for(auto&a:parents){
 if(p.size()==3004||Clock::now()>end)break;depth++;
 for(int i=0;i<15;i++)for(int j=0;j<i;j++)search(del(del(a,i),j));
 }
 cout<<"two-replacement processedSeeds "<<depth<<" distinct13 "<<base.size()<<" distinct14 "<<seen14.size()<<" finals "<<cand<<" known15 "<<p.size()<<endl;
}
'''
gs=[nx.from_graph6_bytes(s.encode()) for s in seeds]
data="".join(str(len(g))+" "+" ".join(str(sum(1<<j for j in g[i])) for i in range(len(g)))+"\n" for g in gs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"c.cpp"; e=Path(t)/"c"; s.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e.resolve())],input=data,text=True,timeout=282,check=True)
```
