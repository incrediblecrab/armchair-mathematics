```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Equal-degree antipodal stars: exchange the two centers so that the first
# star uses at most half of the total residual degree on R. Its core alone
# must then pass the full two-exit test. No enumeration of the second
# star's internal edges is needed if every such core fails.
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
int escape(const G&a,int d){
 int h=a.size();U f=F(h),u=f;for(int i=0;i<h;i++)if(pc(a[i])>=d)u^=1u<<i;
 G m;for(U x=u;x;x=(x-1)&u)if(pc(x)<d){G b=make(a,{x});if(!path(b)&&two(b,b,f))m.push_back(x);}
 int n=m.size();vector<vector<int>>off(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
 G b=make(a,{m[i],m[j]});off[i][j]=off[j][i]=deg(b)<=d&&!path(b);}
 for(int w=0;w<n;w++){vector<array<U,2>>tri;
 for(int y=0;y<n;y++)if(off[w][y])for(int z=0;z<=y;z++)if(off[w][z]&&off[y][z]){
 G b=make(a,{m[w],m[y],m[z]});if(deg(b)<=d&&!path(b))tri.push_back({m[y],m[z]});}
 for(U rem=f^m[w];rem;){U c=comp(a,rem);rem^=c;bool ok=true;
 E(i,m[w]){if(!(c&a[i]))continue;bool has=false;for(U rr=c&~a[i];rr&&!has;){U q=comp(a,rr);rr^=q;
 for(auto [y,z]:tri)if((y&q)&&(z&q)&&!((y|z)&(1u<<i))){has=true;break;}}
 if(!has){ok=false;break;}}if(ok)return m[w];}}
 return 0;
}
using Clock=chrono::steady_clock;
struct Search{
 int d,r,budget;G R,M,reg;vector<vector<int>> tag,cross;vector<vector<int>> maps;vector<int>chosen;int used[20]={};
 long long nodes=0,packs=0,optim=0,leaves=0,cores=0,surv=0;Clock::time_point end;bool stop=false;
 bool tick(){if((++nodes&8191)==0&&Clock::now()>end)stop=true;return stop;}
 bool hard(const G&a){for(U q:reg)if(one(a,q))return true;return false;}
 bool orbit(){auto s=chosen;sort(s.begin(),s.end());
 for(auto&p:maps){vector<int>v;for(int j:chosen)v.push_back(p[j]);sort(v.begin(),v.end());if(v<s)return false;}return true;}
 bool independent(const G&lo){U sats=F(d)<<(r+1);
 E(i,sats){U a=sats&~(lo[i]|1u<<i);bool yes=false;E(j,a)if(a&~(lo[j]|1u<<j)){yes=true;break;}if(!yes)return false;}return true;}
 void edge(G&lo,G&hi,const vector<pair<int,int>>&free,int k){
 if(tick()||!independent(lo))return;
 if(k==(int)free.size()){leaves++;if(!fold(lo)&&comp(lo,F(lo.size()))==F(lo.size())&&!path(lo)&&two(lo,lo,F(lo.size()))){
 cores++;int w=escape(lo,d);if(w){surv++;cout<<"EXIT "<<g6(lo)<<" "<<w<<endl;}}return;}
 if(k&&k%4==0&&!two(lo,hi,F(lo.size())))return;
 auto [i,j]=free[k];U bi=1u<<i,bj=1u<<j;
 hi[i]^=bj;hi[j]^=bi;edge(lo,hi,free,k+1);hi[i]^=bj;hi[j]^=bi;
 if(pc(lo[i])<d&&pc(lo[j])<d){lo[i]|=bj;lo[j]|=bi;edge(lo,hi,free,k+1);lo[i]^=bj;lo[j]^=bi;}
 }
 void masks(int start,int cost){
 if(tick())return;int k=chosen.size();
 if(k==d){
 G lo=add(R,0);for(int x:chosen)lo=add(lo,M[x]|(1u<<r));
 for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(i!=j&&!(lo[i]&~(lo[j]|1u<<j)))return;
 if(!orbit())return;
 // Relax the other side: allow all still-possible masks and count all
 // copies up to their residual capacities, ignoring competition for now.
 int slots=0;U oppunion=0;vector<U>opp;
 for(int z=0;z<(int)M.size();z++){
 int cap=d;E(i,M[z])cap=min(cap,d-pc(lo[i]));if(!cap)continue;
 bool ok=true;for(int x:chosen)if(!cross[x][z]){ok=false;break;}if(!ok)continue;
 if(!tag[z][z])cap=min(cap,1);slots+=cap;oppunion|=M[z];opp.push_back(M[z]);}
 if(slots<d)return;
 for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(i!=j&&!(R[i]&~(R[j]|1u<<j))){
 bool split=false;for(U x:opp)if((x&(1u<<i))&&!(x&(1u<<j))){split=true;break;}if(!split)return;}
 G hi=lo;vector<pair<int,int>>free;
 for(int i=0;i<d;i++)for(int j=0;j<i;j++){int t=tag[chosen[i]][chosen[j]],a=r+1+i,b=r+1+j;
 if(t&2){hi[a]|=1u<<b;hi[b]|=1u<<a;if(t==2){lo[a]|=1u<<b;lo[b]|=1u<<a;}else free.emplace_back(a,b);}}
 if(deg(lo)>d||!independent(lo))return;
 for(int i=0;i<(int)lo.size();i++)for(int j=0;j<(int)lo.size();j++)if(i!=j&&!(hi[i]&~(lo[j]|1u<<j)))return;
 packs++;if(!hard(lo)||!two(lo,hi,F(lo.size())))return;optim++;edge(lo,hi,free,0);return;
 }
 for(int z=start;z<(int)M.size();z++){
 int w=pc(M[z]);if(cost+w*(d-k)>budget)break;
 bool ok=true;E(i,M[z])if(used[i]+pc(R[i])>=d){ok=false;break;}if(!ok)continue;
 for(int j:chosen)if(!tag[j][z]){ok=false;break;}if(!ok)continue;
 chosen.push_back(z);if(k>1||orbit()){E(i,M[z])used[i]++;masks(z,cost+w);E(i,M[z])used[i]--;}
 chosen.pop_back();if(stop)return;
 }}
 void run(const G&a,int D){
 R=a;d=D;r=a.size();U f=F(r);M.clear();reg.clear();maps.clear();chosen.clear();
 if(deg(a)>d||path(a)||find(a.begin(),a.end(),0)!=a.end())return;
 int sum=0;for(U z:a)sum+=d-pc(z);budget=sum/2;if(budget<d)return;
 for(U s=f;s;){U q=comp(a,s);s^=q;if(pc(q)>=4&&one(a,q))reg.push_back(q);}if(reg.empty())return;
 G base=add(a,0);
 for(U x=1;x<=f;x++)if(pc(x)<d){G b=add(base,x|(1u<<r));if(deg(b)<=d&&!path(b)&&hard(b))M.push_back(x);}
 sort(M.begin(),M.end(),[](U x,U y){return make_pair(pc(x),x)<make_pair(pc(y),y);});
 if(M.empty()||d*pc(M[0])>budget)return;
 map<U,int> id;for(int i=0;i<(int)M.size();i++)id[M[i]]=i;
 vector<int> p(r);iota(p.begin(),p.end(),0);
 // Omitting automorphisms only increases the search; identity suffices at r>8.
 do{bool ok=true;for(int i=0;i<r&&ok;i++){U z=0;E(j,a[i])z|=1u<<p[j];ok=z==a[p[i]];}if(!ok)continue;
 vector<int>m;for(U x:M){U z=0;E(i,x)z|=1u<<p[i];m.push_back(id.at(z));}if(!is_sorted(m.begin(),m.end()))maps.push_back(m);
 }while(r<=8&&next_permutation(p.begin(),p.end()));
 int n=M.size();tag.assign(n,vector<int>(n));cross=tag;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int e=0;e<=1;e++)for(int op=0;op<=1;op++){
 G b=op?add(base,0):base;int b0=b.size();
 b=add(add(b,M[i]|1u<<r),M[j]|1u<<(r+op)|U(e)<<b0);
 if(deg(b)<=d&&!path(b)&&hard(b)){auto&t=op?cross:tag;t[i][j]|=1<<e;t[j][i]=t[i][j];}}
 masks(0,0);
 }
};
int main(){
 int r;map<int,vector<G>>atl;while(cin>>r){G a(r);for(U&z:a)cin>>z;atl[r].push_back(a);}
 Search s;s.end=Clock::now()+chrono::seconds(268);
 int done=0;for(auto&a:atl[6]){s.run(a,8);if(s.stop)break;done++;}
 cout<<"degree8 Rcompleted "<<done<<"/"<<atl[6].size()<<" nodes "<<s.nodes<<" halfpacks "<<s.packs<<" optimistic "<<s.optim<<" leaves "<<s.leaves<<" resistantLabeledCores "<<s.cores<<" survivingExitMasksExist "<<s.surv<<endl;
}
'''
gs=[g for g in nx.graph_atlas_g() if len(g)==6]
data="".join("6 "+" ".join(str(sum(1<<j for j in g[i])) for i in range(6))+"\n" for g in gs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e.resolve())],input=data,text=True,timeout=281,check=True)
```
