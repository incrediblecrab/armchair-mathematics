```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Remaining degree-seven case: both antipodal 16-cores must be fold-free.
# A fold to one of the 3,003 recovered 15-cores was tested in turn 16.
# For the missing predecessor its empty endpoint closure forces every
# attachment to miss all 15 old vertices, which precludes an exit pair.
# With both cores fold-free, each satellite has a nonzero trace on R.
# Enumerate the lighter star; retain future opposite masks throughout.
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
using namespace std; using U=uint32_t; using G=vector<U>;
int pc(U x){return __builtin_popcount(x);}int ix(U x){return __builtin_ctz(x);}
#define E(i,S) for(U f##i=(S);f##i;f##i&=f##i-1)for(int i=ix(f##i),o##i=1;o##i;o##i=0)
U F(int n){return (1u<<n)-1;}
G add(G a,U x){U b=1u<<a.size();E(i,x)a[i]|=b;a.push_back(x);return a;}
int deg(const G&a){int d=0;for(U s:a)d=max(d,pc(s));return d;}
U comp(const G&a,U s){U f=s&-s,c=0;while(f){c|=f;U z=0;E(i,f)z|=a[i];f=z&s&~c;}return c;}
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
void cr(const G&a,G c,G&best){
 for(size_t p=0;p<c.size();p++){G d;bool ch=false;for(U s:c){if(!(s&(s-1))){d.push_back(s);continue;}U buck[20]={};
 E(i,s)buck[pc(a[i]&c[p])]|=1u<<i;int k=0;for(U z:buck)if(z){k++;d.push_back(z);}ch|=k>1;}if(ch){c.swap(d);p=size_t(-1);}}
 int q=-1;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&(q<0||pc(c[i])<pc(c[q])))q=i;
 if(q<0){G v(c.size());for(int i=0;i<(int)c.size();i++)for(int j=0;j<(int)c.size();j++)if(a[ix(c[i])]&c[j])v[i]|=1u<<j;
 if(best.empty()||v<best)best.swap(v);return;}
 U seen=0,s=c[q];E(i,s){bool skip=false;E(j,seen)if(!((a[i]^a[j])&~((1u<<i)|(1u<<j)))){skip=true;break;}
 if(skip)continue;U b=1u<<i;seen|=b;G d=c;d[q]=b;d.insert(d.begin()+q+1,s^b);cr(a,d,best);}
}
G can(const G&a){G b;cr(a,{F(a.size())},b);return b;}
string g6(const G&a){string s(1,char(63+a.size()));int b=0,k=0;for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++){b=2*b+bool(a[j]&(1u<<i));if(++k==6){s+=char(63+b);b=k=0;}}if(k)s+=char(63+(b<<(6-k)));return s;}
G make(const G&a,const G&m){G b=add(a,0);for(U x:m)b=add(b,x|(1u<<a.size()));return b;}
U live(const G&a,int d){
 U f=F(a.size()),u=f;for(int i=0;i<(int)a.size();i++)if(pc(a[i])>=d)u^=1u<<i;
 G trails[20];E(i,u)E(j,a[i])E(k,a[j]&~(a[i]|1u<<i))E(l,a[k]&~(a[j]|a[i]|1u<<i|1u<<j))
 trails[i].push_back((1u<<j)|(1u<<k)|(1u<<l));
 for(;;){U v=u;E(i,u)for(U p:trails[i])if(!(p&u)){v^=1u<<i;break;}if(v==u)break;u=v;}
 G m;for(U x=u;x;x=(x-1)&u)if(pc(x)<d){bool ok=true;E(i,x){for(U p:trails[i])if(!(p&x)){ok=false;break;}if(!ok)break;}
 if(ok){G b=make(a,{x});if(!path(b)&&two(b,b,f))m.push_back(x);}}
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
 G R,M,qs;vector<vector<unsigned char>>same,cross;vector<pair<int,int>>dom;
 vector<int>L;int used[8]={},reserve[8]={},budget=0;
 long long nodes=0,packs=0,optim=0,leaves=0,cores=0,survive=0,at=0,cap=0;bool stop=false;
 set<G> tested;Clock::time_point deadline;
 bool tick(){++nodes;if(nodes-at>cap||((nodes&4095)==0&&Clock::now()>deadline))stop=true;return stop;}
 bool hard(const G&a){for(U q:qs)if(one(a,q))return true;return false;}
 bool potential(const G&lo,const G&hi){
 for(int i=0;i<16;i++){if(pc(lo[i])>7)return false;
 for(int j=0;j<16;j++)if(j!=i&&!(hi[i]&~(lo[j]|1u<<j)))return false;}
 U S=F(7)<<9;E(i,S){U a=S&~(lo[i]|1u<<i);bool yes=false;E(j,a)if(a&~(lo[j]|1u<<j)){yes=true;break;}if(!yes)return false;}
 return true;}
 void edges(G&lo,G&hi,const vector<pair<int,int>>&free,int k){
 if(tick()||!potential(lo,hi))return;
 if(k==(int)free.size()){leaves++;if(!path(lo)&&comp(lo,F(16))==F(16)&&two(lo,lo,F(16))){
 cores++;G b=can(lo);if(tested.insert(b).second){U x=live(b,7);if(x){survive++;cout<<"LIVE "<<g6(b)<<" "<<x<<endl;}}}return;}
 if(k&&k%4==0&&!two(lo,hi,F(16)))return;
 auto [i,j]=free[k];U bi=1u<<i,bj=1u<<j;hi[i]^=bj;hi[j]^=bi;
 edges(lo,hi,free,k+1);hi[i]^=bj;hi[j]^=bi;
 if(pc(lo[i])<7&&pc(lo[j])<7){lo[i]|=bj;lo[j]|=bi;edges(lo,hi,free,k+1);lo[i]^=bj;lo[j]^=bi;}
 }
 void masks(int start,int cost){
 if(tick())return;int k=L.size();
 if(k==7){
 for(auto [i,j]:dom){bool split=false;for(int z:L)if((M[z]&(1u<<i))&&!(M[z]&(1u<<j))){split=true;break;}if(!split)return;}
 G lo=add(R,0);for(int x:L)lo=add(lo,M[x]|256);
 G hi=lo;vector<pair<int,int>>free;
 for(int i=0;i<7;i++)for(int j=0;j<i;j++){
 int t=same[L[i]][L[j]],a=9+i,b=9+j;
 if(t&2){hi[a]|=1u<<b;hi[b]|=1u<<a;if(t==2){lo[a]|=1u<<b;lo[b]|=1u<<a;}else free.emplace_back(a,b);}}
 if(!potential(lo,hi))return;
 vector<U>opp;int slots=0;
 for(int z=0;z<(int)M.size();z++){int c=7,forced=0;E(i,M[z])c=min(c,7-pc(lo[i]));
 if(!c)continue;for(int i=0;i<7;i++){int t=cross[L[i]][z];if(!t){c=0;break;}if(t==2){forced++;c=min(c,7-pc(lo[9+i]));}}
 if(!c||forced+1+pc(M[z])>7)continue;if(!same[z][z])c=min(c,1);slots+=c;opp.push_back(M[z]);}
 if(slots<7)return;
 for(auto [i,j]:dom){bool split=false;for(U x:opp)if((x&(1u<<i))&&!(x&(1u<<j))){split=true;break;}if(!split)return;}
 packs++;if(!hard(lo)||!two(lo,hi,F(16)))return;optim++;edges(lo,hi,free,0);return;
 }
 for(int z=start;z<(int)M.size();z++){int w=pc(M[z]);if(cost+w*(7-k)>budget)break;
 bool ok=true;E(i,M[z])if(used[i]+reserve[i]+pc(R[i])>=7){ok=false;break;}if(!ok)continue;
 for(int j:L)if(!same[j][z]){ok=false;break;}if(!ok)continue;
 L.push_back(z);E(i,M[z])used[i]++;masks(z,cost+w);E(i,M[z])used[i]--;L.pop_back();if(stop)return;}
 }
 void run(const G&a,long long lim){
 R=a;qs.clear();M.clear();L.clear();dom.clear();fill(reserve,reserve+8,0);stop=false;at=nodes;cap=lim;
 if(path(a)||find(a.begin(),a.end(),0)!=a.end())return;
 int sum=0;for(U s:a)sum+=pc(s);budget=(56-sum)/2;
 for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j&&!(a[i]&~(a[j]|1u<<j))){dom.emplace_back(i,j);reserve[i]=1;if(pc(a[i])>5)return;}
 for(U s=255;s;){U q=comp(a,s);s^=q;if(pc(q)>=4&&one(a,q))qs.push_back(q);}if(qs.empty())return;
 G base=add(a,0);
 for(U x=1;x<256;x++){if(pc(x)>6)continue;G b=add(base,x|256);if(deg(b)<=7&&!path(b)&&hard(b))M.push_back(x);}
 sort(M.begin(),M.end(),[](U x,U y){return make_pair(pc(x),x)<make_pair(pc(y),y);});
 if(M.empty()||7*pc(M[0])>budget)return;
 for(auto [i,j]:dom){bool can=false;for(U x:M)if((x&(1u<<i))&&!(x&(1u<<j))){can=true;break;}if(!can)return;}
 int n=M.size();same.assign(n,vector<unsigned char>(n));cross=same;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int e=0;e<2;e++)for(int op=0;op<2;op++){
 G b=op?add(base,0):base;int b0=b.size();b=add(add(b,M[i]|256),M[j]|1u<<(8+op)|U(e)<<b0);
 if(deg(b)<=7&&!path(b)&&hard(b)){auto&t=op?cross:same;t[i][j]|=1<<e;t[j][i]=t[i][j];}}
 masks(0,0);
 }
};
int main(){
 set<G>atlas;int n;while(cin>>n){G a(n);for(U&z:a)cin>>z;for(U x=0;x<=127;x++)atlas.insert(can(add(a,x)));}
 if(atlas.size()!=12346)return 2;
 vector<G> todo(atlas.begin(),atlas.end());Search s;s.deadline=Clock::now()+chrono::seconds(257);int done=0;
 for(long long lim:{10000LL,150000LL,3000000LL,1000000000LL}){
 vector<G>pending;int i=0;
 for(;i<(int)todo.size()&&Clock::now()<s.deadline;i++){s.run(todo[i],lim);if(s.stop)pending.push_back(todo[i]);else done++;}
 pending.insert(pending.end(),todo.begin()+i,todo.end());todo.swap(pending);
 cout<<"budget "<<lim<<" exhaustedR "<<done<<" remaining "<<todo.size()<<" distinct resistant cores "<<s.tested.size()<<" surviving "<<s.survive<<endl;
 if(todo.empty()||Clock::now()>=s.deadline)break;
 }
 map<int,int>byedges;for(auto&a:todo){int e=0;for(U x:a)e+=pc(x);byedges[e/2]++;}
 cout<<"unresolved R by edges";for(auto [e,c]:byedges)cout<<" "<<e<<":"<<c;cout<<"\n";
 cout<<"nodes incl repeated partial searches "<<s.nodes<<" unique full cores tested "<<s.tested.size()<<" exit survivors "<<s.survive<<endl;
}
'''
gs=[g for g in nx.graph_atlas_g() if len(g)==7]
data="".join("7 "+" ".join(str(sum(1<<j for j in g[i])) for i in range(7))+"\n" for g in gs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"experiment.cpp";e=Path(t)/"experiment";s.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e.resolve())],input=data,text=True,timeout=283,check=True)
```
