```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Target the exceptional degree-eight case. If the sole unrecovered
# internal-degree-seven core has the reported fingerprint, its endpoint
# closure at degree seven is empty. Thus every one of the eight satellites
# must touch an internal-degree-seven vertex, and those witnesses are
# distinct. Choosing one witness u gives degree-eight centers u,v with
# exactly ONE common neighbor. Deleting their closed stars leaves seven
# vertices. Both 15-vertex cores must be exceptional, or an already tested
# branch wins. Enumerate the lighter of the two seven-satellite traces.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;using U=uint32_t;using G=vector<U>;
int pc(U x){return __builtin_popcount(x);}int ix(U x){return __builtin_ctz(x);}
#define E(i,S) for(U f##i=(S);f##i;f##i&=f##i-1)for(int i=ix(f##i),o##i=1;o##i;o##i=0)
U F(int n){return (1u<<n)-1;}
G add(G a,U x){U b=1u<<a.size();E(i,x)a[i]|=b;a.push_back(x);return a;}
int deg(const G&a){int d=0;for(U s:a)d=max(d,pc(s));return d;}
U comp(const G&a,U s){U f=s&-s,c=0;while(f){c|=f;U z=0;E(i,f)z|=a[i];f=z&s&~c;}return c;}
bool fold(const G&a){for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)a.size();j++)if(i!=j&&!(a[i]&~(a[j]|1u<<j)))return true;return false;}
bool dfs(const G&a,int i,U u,int k){U z=a[i]&u;if(k==1)return z;E(j,z)if(dfs(a,j,u&~a[i],k-1))return true;return false;}
bool path(const G&a){for(int i=0;i<(int)a.size();i++)if(dfs(a,i,F(a.size())^(1u<<i),5))return true;return false;}
bool one(const G&a,U r){
 int n=a.size();U N[25],s[25],t[25];for(int i=0;i<n;i++){N[i]=a[i]|(1u<<i);if(!(s[i]=r&~N[i]))return false;}
 for(;;){for(int i=0;i<n;i++){U z=s[i];E(j,s[i])z|=a[j];t[i]=z;}
 bool ch=false;for(int i=0;i<n;i++){U z=s[i];E(j,N[i])z&=t[j];if(!z)return false;ch|=s[i]!=z;s[i]=z;}if(!ch)return true;}
}
bool two(const G&a,const G&hi,U r){
 int n=a.size();U N[25],s[25][25],b[25][25],t[25][25];
 for(int i=0;i<n;i++)N[i]=a[i]|(1u<<i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(s[i][j]=r&~(N[i]|N[j])))return false;
 for(;;){for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];E(k,s[i][j])z|=hi[k];b[i][j]=b[j][i]=z;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){U z=F(n);E(k,N[i])z&=b[k][j];t[i][j]=z;}
 bool ch=false;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];E(k,N[j])z&=t[i][k];if(!z)return false;ch|=s[i][j]!=z;s[j][i]=s[i][j]=z;}if(!ch)return true;}
}
string g6(const G&a){string s(1,char(63+a.size()));int b=0,k=0;for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++){b=2*b+bool(a[j]&(1u<<i));if(++k==6){s+=char(63+b);b=k=0;}}if(k)s+=char(63+(b<<(6-k)));return s;}
G make(const G&a,const G&m){G b=add(a,0);for(U x:m)b=add(b,x|(1u<<a.size()));return b;}
U live(const G&a,int d){
 U f=F(a.size()),u=f;for(int i=0;i<(int)a.size();i++)if(pc(a[i])>=d)u^=1u<<i;
 G m;for(U x=u;x;x=(x-1)&u)if(pc(x)<d){G b=make(a,{x});if(!path(b)&&two(b,b,f))m.push_back(x);}
 int n=m.size();vector<vector<int>>edge(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
 G b=make(a,{m[i],m[j]});if(deg(b)<=d&&!path(b))edge[i][j]=edge[j][i]=1;}
 for(int w=0;w<n;w++){vector<pair<U,U>>T;
 for(int y=0;y<n;y++)if(edge[w][y])for(int z=0;z<=y;z++)if(edge[w][z]&&edge[y][z]){
 G b=make(a,{m[w],m[y],m[z]});if(deg(b)<=d&&!path(b))T.emplace_back(m[y],m[z]);}
 for(U rem=f^m[w];rem;){U c=comp(a,rem);rem^=c;bool ok=true;
 E(i,m[w]){if(!(c&a[i]))continue;bool has=false;for(U rr=c&~a[i];rr&&!has;){U q=comp(a,rr);rr^=q;
 for(auto [y,z]:T)if((y&q)&&(z&q)&&!((y|z)&(1u<<i))){has=true;break;}}
 if(!has){ok=false;break;}}if(ok)return m[w];}}return 0;
}
using Clock=chrono::steady_clock;
struct Search{
 G R,M,qs;vector<vector<unsigned char>>same,cross;vector<vector<int>>autos;vector<int>L;int used[7]={},budget;
 long long nodes=0,packs=0,optim=0,leaves=0,cores=0,survive=0;Clock::time_point end;bool stop=false;
 bool tick(){if((++nodes&8191)==0&&Clock::now()>end)stop=true;return stop;}
 bool hard(const G&a){for(U q:qs)if(one(a,q))return true;return false;}
 bool orbit(){for(auto&p:autos){vector<int>v;for(int j:L)v.push_back(p[j]);sort(v.begin(),v.end());if(v<L)return false;}return true;}
 bool potential(const G&lo,const G&hi){
 int h=0;for(int i=0;i<15;i++){if(pc(lo[i])>7)return false;h+=pc(hi[i])>=7;
 for(int j=0;j<15;j++)if(j!=i&&!(hi[i]&~(lo[j]|1u<<j)))return false;}
 return h>=8;}
 void edges(G&lo,G&hi,const vector<pair<int,int>>&free,int k){
 if(tick()||!potential(lo,hi))return;
 if(k==(int)free.size()){leaves++;if(!path(lo)&&comp(lo,F(15))==F(15)&&two(lo,lo,F(15))){
 cores++;U x=live(lo,8);if(x){survive++;cout<<"LIVE "<<g6(lo)<<" "<<x<<endl;}}return;}
 if(k&&k%4==0&&!two(lo,hi,F(15)))return;
 auto [i,j]=free[k];U bi=1u<<i,bj=1u<<j;hi[i]^=bj;hi[j]^=bi;
 edges(lo,hi,free,k+1);hi[i]^=bj;hi[j]^=bi;
 if(pc(lo[i])<7&&pc(lo[j])<7){lo[i]|=bj;lo[j]|=bi;edges(lo,hi,free,k+1);lo[i]^=bj;lo[j]^=bi;}
 }
 void masks(int start,int cost){
 if(tick())return;int k=L.size();
 if(k==7){
 G lo=add(R,0);for(int x:L)lo=add(lo,M[x]|128);
 for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(i!=j&&!(lo[i]&~(lo[j]|1u<<j)))return;
 if(!orbit())return;
 G hi=lo;vector<pair<int,int>>free;
 for(int i=0;i<7;i++)for(int j=0;j<i;j++){
 int t=same[L[i]][L[j]],a=8+i,b=8+j;
 if(t&2){hi[a]|=1u<<b;hi[b]|=1u<<a;if(t==2){lo[a]|=1u<<b;lo[b]|=1u<<a;}else free.emplace_back(a,b);}}
 if(!potential(lo,hi))return;
 vector<U>opp;int slots=0;
 for(int z=0;z<(int)M.size();z++){int c=7,forced=0;E(i,M[z])c=min(c,8-pc(lo[i]));
 if(!c)continue;for(int i=0;i<7;i++){int t=cross[L[i]][z];if(!t){c=0;break;}if(t==2){forced++;c=min(c,8-pc(lo[8+i]));}}
 if(!c||forced+1+pc(M[z])>8)continue;if(!same[z][z])c=min(c,1);slots+=c;opp.push_back(M[z]);}
 if(slots<7)return;
 for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(i!=j&&!(R[i]&~(R[j]|1u<<j))){
 bool split=false;for(U x:opp)if((x&(1u<<i))&&!(x&(1u<<j))){split=true;break;}if(!split)return;}
 packs++;if(!hard(lo)||!two(lo,hi,F(15)))return;optim++;edges(lo,hi,free,0);return;
 }
 for(int z=start;z<(int)M.size();z++){int w=pc(M[z]);if(cost+w*(7-k)>budget)break;
 bool ok=true;E(i,M[z])if(used[i]+pc(R[i])>=7){ok=false;break;}if(!ok)continue;
 for(int j:L)if(!same[j][z]){ok=false;break;}if(!ok)continue;
 L.push_back(z);if(k>1||orbit()){E(i,M[z])used[i]++;masks(z,cost+w);E(i,M[z])used[i]--;}
 L.pop_back();if(stop)return;}
 }
 void run(const G&a){
 R=a;qs.clear();M.clear();autos.clear();L.clear();
 if(path(a)||find(a.begin(),a.end(),0)!=a.end())return;
 budget=28;for(U s:a)budget-=pc(s); // reset below to (56-sum degrees)/2
 int sum=0;for(U s:a)sum+=pc(s);budget=(56-sum)/2;
 for(U s=127;s;){U q=comp(a,s);s^=q;if(pc(q)>=4&&one(a,q))qs.push_back(q);}if(qs.empty())return;
 G base=add(a,0);
 for(U x=1;x<128;x++){G b=add(base,x|128);if(deg(b)<=7&&!path(b)&&hard(b))M.push_back(x);}
 sort(M.begin(),M.end(),[](U x,U y){return make_pair(pc(x),x)<make_pair(pc(y),y);});
 if(M.empty()||7*pc(M[0])>budget)return;
 map<U,int>id;for(int i=0;i<(int)M.size();i++)id[M[i]]=i;
 vector<int>p(7);iota(p.begin(),p.end(),0);
 do{bool ok=true;for(int i=0;i<7&&ok;i++){U z=0;E(j,a[i])z|=1u<<p[j];ok=z==a[p[i]];}if(!ok)continue;
 vector<int>v;for(U x:M){U z=0;E(i,x)z|=1u<<p[i];v.push_back(id.at(z));}if(!is_sorted(v.begin(),v.end()))autos.push_back(v);
 }while(next_permutation(p.begin(),p.end()));
 int n=M.size();same.assign(n,vector<unsigned char>(n));cross=same;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int e=0;e<2;e++)for(int op=0;op<2;op++){
 G b=op?add(base,0):base;int b0=b.size();b=add(add(b,M[i]|128),M[j]|1u<<(7+op)|U(e)<<b0);
 if(deg(b)<=(op?8:7)&&!path(b)&&hard(b)){auto&t=op?cross:same;t[i][j]|=1<<e;t[j][i]=t[i][j];}}
 masks(0,0);
 }
};
int main(){
 vector<G>atlas;int n;while(cin>>n){G a(n);for(U&z:a)cin>>z;atlas.push_back(a);}
 Search s;s.end=Clock::now()+chrono::seconds(268);int done=0;
 for(auto&a:atlas){s.run(a);if(s.stop)break;done++;if(done%200==0)cout<<"through "<<done<<" nodes "<<s.nodes<<" cores "<<s.cores<<endl;}
 cout<<"R7 completed "<<done<<"/"<<atlas.size()<<" nodes "<<s.nodes<<" halfpacks "<<s.packs<<" optimistic "<<s.optim<<" leaves "<<s.leaves<<" resistantLabeled "<<s.cores<<" surviving "<<s.survive<<endl;
}
'''
gs=[g for g in nx.graph_atlas_g() if len(g)==7]
data="".join("7 "+" ".join(str(sum(1<<j for j in g[i])) for i in range(7))+"\n" for g in gs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e.resolve())],input=data,text=True,timeout=281,check=True)
```
