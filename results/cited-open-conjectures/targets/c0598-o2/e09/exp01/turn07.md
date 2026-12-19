```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Enumerate satellite masks before their mutual edges. With all masks fixed,
# test an optimistic game: cops may use only forced edges, robber may use
# every unassigned edge. A cop win rejects every completion at once.
roots = r"""MKN???@?gE@~S}g}?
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
M?CaC?NKqiTPrC{G?""".splitlines()
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;using G=vector<U>;
int pc(U x){return __builtin_popcount(x);}int ix(U x){return __builtin_ctz(x);}
#define EA(i,S) for(U f##i=(S);f##i;f##i&=f##i-1)for(int i=ix(f##i),o##i=1;o##i;o##i=0)
U F(int n){return (1u<<n)-1;}
G add(G a,U x){U b=1u<<a.size();EA(i,x)a[i]|=b;a.push_back(x);return a;}
int deg(const G&a){int d=0;for(U s:a)d=max(d,pc(s));return d;}
U comp(const G&a,U s){U f=s&-s,c=0;while(f){c|=f;U z=0;EA(i,f)z|=a[i];f=z&s&~c;}return c;}
bool fold(const G&a){for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)a.size();j++)if(i!=j&&!(a[i]&~(a[j]|1u<<j)))return true;return false;}
bool dfs(const G&a,int i,U u,int k){U z=a[i]&u;if(k==1)return z;EA(j,z)if(dfs(a,j,u&~a[i],k-1))return true;return false;}
bool path(const G&a){for(int i=0;i<(int)a.size();i++)if(dfs(a,i,F(a.size())^(1u<<i),5))return true;return false;}
bool res1(const G&a,U r){
 int n=a.size();U N[20],s[20],t[20];
 for(int i=0;i<n;i++){N[i]=a[i]|(1u<<i);if(!(s[i]=r&~N[i]))return false;}
 for(;;){for(int i=0;i<n;i++){U z=s[i];EA(j,s[i])z|=a[j];t[i]=z;}
 bool ch=false;for(int i=0;i<n;i++){U z=s[i];EA(j,N[i])z&=t[j];if(!z)return false;ch|=s[i]!=z;s[i]=z;}if(!ch)return true;}
}
bool res2(const G&a,const G&hi){
 int n=a.size();U N[20],s[20][20],b[20][20],t[20][20],r=F(n);
 for(int i=0;i<n;i++)N[i]=a[i]|(1u<<i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(s[i][j]=r&~(N[i]|N[j])))return false;
 for(;;){for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];EA(k,s[i][j])z|=hi[k];b[i][j]=b[j][i]=z;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){U z=r;EA(k,N[i])z&=b[k][j];t[i][j]=z;}
 bool ch=false;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];EA(k,N[j])z&=t[i][k];if(!z)return false;ch|=s[i][j]!=z;s[j][i]=s[i][j]=z;}if(!ch)return true;}
}
void cr(const G&a,G c,G&best){
 for(size_t p=0;p<c.size();p++){G d;bool ch=false;for(U s:c){if(!(s&(s-1))){d.push_back(s);continue;}U buck[20]={};
 EA(i,s)buck[pc(a[i]&c[p])]|=1u<<i;int k=0;for(U z:buck)if(z){k++;d.push_back(z);}ch|=k>1;}if(ch){c.swap(d);p=size_t(-1);}}
 int q=-1;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&(q<0||pc(c[i])<pc(c[q])))q=i;
 if(q<0){G v(c.size());for(int i=0;i<(int)c.size();i++)for(int j=0;j<(int)c.size();j++)if(a[ix(c[i])]&c[j])v[i]|=1u<<j;
 if(best.empty()||v<best)best.swap(v);return;}
 U seen=0,s=c[q];EA(i,s){bool skip=false;EA(j,seen)if(!((a[i]^a[j])&~((1u<<i)|(1u<<j)))){skip=true;break;}
 if(skip)continue;U b=1u<<i;seen|=b;G d=c;d[q]=b;d.insert(d.begin()+q+1,s^b);cr(a,d,best);}
}
G can(const G&a){G b;cr(a,{F(a.size())},b);return b;}
string g6(const G&a){string s(1,char(63+a.size()));int b=0,k=0;for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++){b=2*b+bool(a[j]&(1u<<i));if(++k==6){s+=char(63+b);b=k=0;}}if(k)s+=char(63+(b<<(6-k)));return s;}
using Clock=chrono::steady_clock;
struct Search{
 int d,r;G R,M,region;vector<vector<unsigned char>> pair;
 vector<vector<int>> maps;vector<int> chosen;int cnt[20]={};
 set<G>&roots;Clock::time_point end;bool stop=false;
 long long nodes=0,multisets=0,optimistic=0,leaves=0;
 Search(set<G>&p):roots(p){}
 bool hard(const G&a){for(U q:region)if(res1(a,q))return true;return false;}
 bool orbitmin(){vector<int>tmp(chosen.size());for(auto&p:maps){
 for(int i=0;i<(int)tmp.size();i++)tmp[i]=p[chosen[i]];
 sort(tmp.begin(),tmp.end());if(tmp<chosen)return false;}return true;}
 void edge(G&lo,G&hi,const vector<pair<int,int>>&free,int k){
 if(stop)return;
 if((++nodes&4095)==0&&Clock::now()>end){stop=true;return;}
 if(k==(int)free.size()){leaves++;if(!fold(lo)&&!path(lo)&&comp(lo,F(14))==F(14)&&res2(lo,lo)){
 G b=can(lo);if(roots.insert(b).second)cout<<"NEW "<<d<<" "<<g6(b)<<endl;}return;}
 if((k==0||k%5==0)&&!res2(lo,hi))return;
 auto [i,j]=free[k];U bi=1u<<i,bj=1u<<j;
 hi[i]^=bj;hi[j]^=bi;edge(lo,hi,free,k+1);hi[i]^=bj;hi[j]^=bi;
 if(pc(lo[i])<d&&pc(lo[j])<d){lo[i]|=bj;lo[j]|=bi;edge(lo,hi,free,k+1);lo[i]^=bj;lo[j]^=bi;}
 }
 void masks(int start){
 if(stop)return;if((++nodes&4095)==0&&Clock::now()>end){stop=true;return;}
 int k=chosen.size();
 if(k==d){
 G lo=add(R,0);for(int x:chosen)lo=add(lo,M[x]|(1u<<r));U f=F(r);
 for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(i!=j&&!(lo[i]&~(lo[j]|1u<<j)))return;
 if(!orbitmin())return;
 vector<std::pair<int,int>>free;
 G hi=lo;
 for(int i=0;i<d;i++)for(int j=0;j<i;j++){
 int a=r+1+i,b=r+1+j,tag=pair[chosen[i]][chosen[j]];
 if(tag&2){hi[a]|=1u<<b;hi[b]|=1u<<a;if(tag==2){lo[a]|=1u<<b;lo[b]|=1u<<a;}else free.emplace_back(a,b);}
 }
 if(deg(lo)>d)return;
 // Even the maximal possible open neighborhood of i cannot escape this fold.
 for(int i=0;i<14;i++)for(int j=0;j<14;j++)if(i!=j&&!(hi[i]&~(lo[j]|1u<<j)))return;
 multisets++;
 if(!hard(lo)||!res2(lo,hi))return;
 optimistic++;edge(lo,hi,free,0);return;
 }
 for(int z=start;z<(int)M.size();z++){
 bool ok=true;EA(i,M[z])if(cnt[i]+pc(R[i])>=d){ok=false;break;}if(!ok)continue;
 for(int w:chosen)if(!pair[w][z]){ok=false;break;}if(!ok)continue;
 chosen.push_back(z);
 if(k>2||orbitmin()){EA(i,M[z])cnt[i]++;masks(z);EA(i,M[z])cnt[i]--;}
 chosen.pop_back();if(stop)return;
 }
 }
 void run(const G&a,int D){
 R=a;d=D;r=R.size();M.clear();region.clear();maps.clear();chosen.clear();
 if(deg(R)>d||path(R)||find(R.begin(),R.end(),0)!=R.end())return;
 U f=F(r);for(U s=f;s;){U c=comp(R,s);s^=c;if(pc(c)>=4&&res1(R,c))region.push_back(c);}
 if(region.empty())return;
 G base=add(R,0);
 for(U x=1;x<=f;x++)if(pc(x)<d){G b=add(base,x|(1u<<r));if(deg(b)<=d&&!path(b)&&hard(b))M.push_back(x);}
 if(M.empty())return;
 vector<int> p(r);iota(p.begin(),p.end(),0);
 do{bool ok=true;for(int i=0;i<r&&ok;i++){U z=0;EA(j,R[i])z|=1u<<p[j];ok=z==R[p[i]];}if(!ok)continue;
 vector<int>m;for(U x:M){U z=0;EA(i,x)z|=1u<<p[i];m.push_back(lower_bound(M.begin(),M.end(),z)-M.begin());}
 if(!is_sorted(m.begin(),m.end()))maps.push_back(m);
 }while(next_permutation(p.begin(),p.end()));
 pair.assign(M.size(),vector<unsigned char>(M.size()));
 for(int i=0;i<(int)M.size();i++)for(int j=0;j<=i;j++)for(int e=0;e<=1;e++){
 G b=add(add(base,M[i]|1u<<r),M[j]|1u<<r|U(e)<<(r+1));
 if(deg(b)<=d&&!path(b)&&hard(b)){pair[i][j]|=1<<e;pair[j][i]=pair[i][j];}}
 masks(0);
 }
};
int main(){
 map<int,vector<G>>atlas;set<G>roots;int n;while(cin>>n){G a(n);for(U&z:a)cin>>z;if(n==14)roots.insert(can(a));else atlas[n].push_back(a);}
 mt19937 rng(704);
 for(int d:{7,6}){
 int r=13-d;auto&rows=atlas[r];shuffle(rows.begin(),rows.end(),rng);
 int prior=0;for(auto&a:roots)prior+=deg(a)==d;
 cout<<"START d="<<d<<" already="<<prior<<endl;
 Search s(roots);s.end=Clock::now()+chrono::seconds(d==7?116:148);
 int finished=0;
 for(auto&a:rows){s.run(a,d);if(s.stop||Clock::now()>s.end)break;finished++;
 int le=0;for(auto&b:roots)le+=(d==7?deg(b)==7:deg(b)<=6);
 if(le==(d==7?14:15))break;}
 cout<<"d "<<d<<" finishedR "<<finished<<"/"<<rows.size()<<" multisets "<<s.multisets<<" optimistic "<<s.optimistic<<" leaves "<<s.leaves<<" known-by-degree";
 map<int,int>h;for(auto&a:roots)h[deg(a)]++;for(auto [k,v]:h)cout<<" "<<k<<":"<<v;cout<<endl;
 }}
'''
# The member "pair" is a table, so qualify the type in its scope.
src = src.replace("const vector<pair<int,int>>&free", "const vector<std::pair<int,int>>&free")
graphs=[nx.from_graph6_bytes(s.encode()) for s in roots]+[g for g in nx.graph_atlas_g() if len(g) in (6,7)]
data="".join(str(len(g))+" "+" ".join(str(sum(1<<j for j in g[i])) for i in range(len(g)))+"\n" for g in graphs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e.resolve())],input=data,text=True,timeout=281,check=True)
```
