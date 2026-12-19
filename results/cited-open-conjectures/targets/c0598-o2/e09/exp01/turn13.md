```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Equal-degree seven centers with disjoint closed neighborhoods leave eight
# vertices R. Test the two-exit condition on both stars before building a
# core. A known two-fold descendant is already excluded (14-core census).
# Thus each star can have at most one zero trace, including isolated R
# vertices in the same fold budget. All prospective exits remain available.
src=r'''
#include <algorithm>
#include <array>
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
bool dfs(const G&a,int i,U u,int k){U z=a[i]&u;if(k==1)return z;E(j,z)if(dfs(a,j,u&~a[i],k-1))return true;return false;}
bool path(const G&a){for(int i=0;i<(int)a.size();i++)if(dfs(a,i,F(a.size())^(1u<<i),5))return true;return false;}
bool one(const G&a,U r){
 int n=a.size();U N[25],s[25],t[25];for(int i=0;i<n;i++){N[i]=a[i]|(1u<<i);if(!(s[i]=r&~N[i]))return false;}
 for(;;){for(int i=0;i<n;i++){U z=s[i];E(j,s[i])z|=a[j];t[i]=z;}
 bool ch=false;for(int i=0;i<n;i++){U z=s[i];E(j,N[i])z&=t[j];if(!z)return false;ch|=s[i]!=z;s[i]=z;}if(!ch)return true;}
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
long long cnt[10]={};map<int,int>lens;
void test(const G&a){
 const int r=8,d=7;U f=F(r);int iso=count(a.begin(),a.end(),0u);
 if(iso>1||path(a))return;cnt[1]++;
 G base=add(add(a,0),0);
 for(U rem=f;rem;){U q=comp(a,rem);rem^=q;if(!one(a,q))continue;cnt[2]++;
 auto ok=[&](const G&b){return deg(b)<=d&&!path(b)&&one(b,q);};
 G m;int budget=0;for(U z:a)budget+=d-pc(z);
 for(U x=0;x<=f;x++){if(pc(x)>=d||(!x&&iso))continue;
 G b=add(base,x|(1u<<r));if(ok(b))m.push_back(x);}
 sort(m.begin(),m.end(),[](U x,U y){return make_pair(pc(x),x)<make_pair(pc(y),y);});
 int n=m.size();if(!n)continue;int w=100;for(U x:m)if(x)w=min(w,pc(x));
 if(2*(d-(!iso&&m[0]==0))*w>budget)continue;cnt[3]++;
 vector<vector<int>>same(n,vector<int>(n)),cross=same;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int e=0;e<2;e++)for(int op=0;op<2;op++){
 if(!op&&!m[i]&&!m[j])continue;
 auto&t=op?cross:same;G b=add(add(base,m[i]|1u<<r),m[j]|1u<<(r+op)|U(e)<<(r+2));
 if(ok(b)){t[i][j]|=1<<e;t[j][i]=t[i][j];}}
 // Keep independent triples of actual distinct satellites (possibly equal
 // positive traces), not just an oriented pair-table clique.
 vector<vector<pair<int,int>>>tri(n);
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(same[i][j]&1)for(int k=0;k<=j;k++)if((same[i][k]&same[j][k]&1)){
 G b=base;for(int p:{i,j,k})b=add(b,m[p]|1u<<r);if(!ok(b))continue;
 tri[i].emplace_back(j,k);tri[j].emplace_back(i,k);tri[k].emplace_back(i,j);}
 vector<int>live(n,1);
 for(;;){auto next=live;for(int i=0;i<n;i++)if(live[i]){
 bool yes=false;
 for(auto [j,k]:tri[i])if(live[j]&&live[k]){
 // All three must coexist with seven prospective opposite satellites.
 int cap=0;for(int z=0;z<n;z++)if(live[z]&&cross[i][z]&&cross[j][z]&&cross[k][z]){
 int c=m[z]?d:1;E(t,m[z])c=min(c,d-pc(a[t])-int((m[i]>>t)&1)-int((m[j]>>t)&1)-int((m[k]>>t)&1));
 if(!same[z][z])c=min(c,1);cap+=max(0,c);if(cap>=d)break;}
 if(cap>=d){yes=true;break;}}
 next[i]=yes;}
 if(next==live)break;live.swap(next);}
 if(!count(live.begin(),live.end(),1))continue;cnt[4]++;
 // Enumerate the lighter star's trace multiset, then seek any opposite
 // multiset fitting the remaining R capacity. This is only a relaxation:
 // its successes are not graphs and are not submitted as counterexamples.
 vector<int>A,B;int use[8]={};bool hit=false;
 auto go=[&](auto&&self,int side,int first,int cost)->void{
 if(hit)return;auto&L=side?B:A;
 if(L.size()==d){
 for(int i:L){bool found=false;for(auto [j,k]:tri[i]){
 int nj=count(L.begin(),L.end(),j),nk=count(L.begin(),L.end(),k);
 if(nj>=(1+int(i==j)+int(j==k))&&nk>=(1+int(i==k)+int(j==k))){found=true;break;}}
 if(!found)return;}
 if(!side)self(self,1,0,0);else hit=true;return;}
 for(int z=first;z<n&&!hit;z++)if(live[z]){
 if(!side&&2*(cost+pc(m[z])*(d-int(L.size())))>budget)break;
 bool fit=true;E(t,m[z])if(use[t]+pc(a[t])>=d){fit=false;break;}if(!fit)continue;
 for(int x:L)if(!same[x][z]){fit=false;break;}
 if(side)for(int x:A)if(!cross[x][z]){fit=false;break;}if(!fit)continue;
 L.push_back(z);E(t,m[z])use[t]++;self(self,side,z,cost+pc(m[z]));E(t,m[z])use[t]--;L.pop_back();
 }};
 go(go,0,0,0);
 if(hit){cnt[5]++;lens[pc(q)]++;if(cnt[5]<=8)cout<<"projection-only "<<g6(a)<<" q="<<q<<endl;}
 }}
int main(){set<G>atl;int k;while(cin>>k){G a(k);for(U&z:a)cin>>z;for(U x=0;x<=F(k);x++)atl.insert(can(add(a,x)));}
 if(atl.size()!=12346)return 2;
 int i=0;for(auto&a:atl){cnt[0]++;test(a);if((++i%1500)==0){cout<<"through "<<i;for(int t=1;t<=5;t++)cout<<" "<<cnt[t];cout<<endl;}}
 cout<<"R8 all / valid R / resistant Q / cheapest fit / triple closure / joint packing";for(int t=0;t<=5;t++)cout<<" "<<cnt[t];
 cout<<" | feasible Q sizes";for(auto [s,v]:lens)cout<<" "<<s<<":"<<v;cout<<endl;
}
'''
gs=[g for g in nx.graph_atlas_g() if len(g)==7]
data="".join("7 "+" ".join(str(sum(1<<j for j in g[i])) for i in range(7))+"\n" for g in gs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    try: subprocess.run([str(e.resolve())],input=data,text=True,timeout=281,check=True)
    except subprocess.TimeoutExpired: print("Time limit; partial rows only.")
```
