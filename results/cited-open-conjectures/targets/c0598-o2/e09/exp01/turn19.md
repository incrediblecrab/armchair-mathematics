```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Revisit the unresolved antipodal degree-seven trace search. Fix the
# robber component Q before selecting masks. Quotient trace prefixes by
# Aut(R,Q). Propagate both future masks and forced induced paths, including
# inside partially specified satellite-edge sets.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;using G=vector<U>;using L=uint64_t;
int pc(U x){return __builtin_popcount(x);}int ix(U x){return __builtin_ctz(x);}
#define E(i,S) for(U f##i=(S);f##i;f##i&=f##i-1)for(int i=ix(f##i),o##i=1;o##i;o##i=0)
U F(int n){return (1u<<n)-1;}
G add(G a,U x){U b=1u<<a.size();E(i,x)a[i]|=b;a.push_back(x);return a;}
int deg(const G&a){int d=0;for(U s:a)d=max(d,pc(s));return d;}
U comp(const G&a,U s){U f=s&-s,c=0;while(f){c|=f;U z=0;E(i,f)z|=a[i];f=z&s&~c;}return c;}
bool dfs(const G&a,const G&hi,int i,U u,int k){U z=a[i]&u;if(k==1)return z;E(j,z)if(dfs(a,hi,j,u&~hi[i],k-1))return true;return false;}
bool path(const G&a,const G&hi){for(int i=0;i<(int)a.size();i++)if(dfs(a,hi,i,F(a.size())^(1u<<i),5))return true;return false;}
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
G make(const G&a,const G&m){G b=add(a,0);for(U x:m)b=add(b,x|(1u<<a.size()));return b;}
int exits(const G&a){
 U f=F(16),u=0;for(int i=0;i<16;i++)if(pc(a[i])<7)u|=1u<<i;
 G m;for(U x=u;x;x=(x-1)&u)if(pc(x)<=6){G b=make(a,{x});if(!path(b,b)&&two(b,b,f))m.push_back(x);}
 int n=m.size();vector<vector<int>>off(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
 G b=make(a,{m[i],m[j]});off[i][j]=off[j][i]=deg(b)<=7&&!path(b,b);}
 for(int w=0;w<n;w++){vector<pair<U,U>>T;
 for(int y=0;y<n;y++)if(off[w][y])for(int z=0;z<=y;z++)if(off[w][z]&&off[y][z]){
 G b=make(a,{m[w],m[y],m[z]});if(deg(b)<=7&&!path(b,b))T.emplace_back(m[y],m[z]);}
 for(U rem=f^m[w];rem;){U c=comp(a,rem);rem^=c;bool ok=true;
 E(i,m[w]){if(!(c&a[i]))continue;bool has=false;for(U rr=c&~a[i];rr&&!has;){U q=comp(a,rr);rr^=q;
 for(auto [y,z]:T)if((y&q)&&(z&q)&&!((y|z)&(1u<<i))){has=true;break;}}
 if(!has){ok=false;break;}}if(ok)return m[w];}}return 0;
}
using Clock=chrono::steady_clock;
struct S{
 G R,M;U Q;vector<vector<unsigned char>> same,cross;
 vector<vector<int>> maps;vector<int>A;vector<L> separate,suffix;
 L req;int available[8],reserve[8],budget;
 set<G> tested;long long nodes=0,at=0,limit=0,packs=0,leaves=0,live=0;bool stop=false;Clock::time_point deadline;
 bool tick(){++nodes;if(nodes-at>limit||((nodes&8191)==0&&Clock::now()>deadline))stop=true;return stop;}
 bool orb(){int k=A.size();array<int,7>v{};
 for(auto&p:maps){for(int i=0;i<k;i++)v[i]=p[A[i]];sort(v.begin(),v.begin()+k);
 if(lexicographical_compare(v.begin(),v.begin()+k,A.begin(),A.end()))return false;}return true;}
 bool potential(const G&lo,const G&hi){
 for(int i=0;i<16;i++){if(pc(lo[i])>7)return false;
 for(int j=0;j<16;j++)if(i!=j&&!(hi[i]&~(lo[j]|1u<<j)))return false;}
 U T=127<<9;E(i,T){U t=T&~(lo[i]|1u<<i);bool yes=false;E(j,t)if(t&~(lo[j]|1u<<j)){yes=true;break;}if(!yes)return false;}return true;}
 void edges(G&lo,G&hi,const vector<pair<int,int>>&free,int k){
 if(tick()||!potential(lo,hi))return;
 if(k%3==0&&(path(lo,hi)||!one(lo,Q)))return;
 if(k==(int)free.size()){leaves++;if(!path(lo,lo)&&comp(lo,F(16))==F(16)&&two(lo,lo,F(16))){
 auto v=can(lo);if(tested.insert(v).second){int w=exits(v);if(w){live++;cout<<"LIVE "<<g6(v)<<" "<<w<<endl;}}}return;}
 if(k%5==0&&!two(lo,hi,F(16)))return;
 auto [i,j]=free[k];U bi=1u<<i,bj=1u<<j;hi[i]^=bj;hi[j]^=bi;
 edges(lo,hi,free,k+1);hi[i]^=bj;hi[j]^=bi;
 if(pc(lo[i])<7&&pc(lo[j])<7){lo[i]|=bj;lo[j]|=bi;edges(lo,hi,free,k+1);lo[i]^=bj;lo[j]^=bi;}
 }
 void endpack(){
 G lo=add(R,0);for(int z:A)lo=add(lo,256|M[z]);G hi=lo;vector<pair<int,int>>free;
 for(int i=0;i<7;i++)for(int j=0;j<i;j++){int t=same[A[i]][A[j]],v=9+i,w=9+j;if(t&2){
 hi[v]|=1u<<w;hi[w]|=1u<<v;if(t==2){lo[v]|=1u<<w;lo[w]|=1u<<v;}else free.emplace_back(v,w);}}
 if(!potential(lo,hi)||!one(lo,Q)||path(lo,hi))return;
 int slots=0;L sep=0;
 for(int z=0;z<(int)M.size();z++){int c=7,forced=0;E(i,M[z])c=min(c,available[i]);if(!c)continue;
 for(int i=0;i<7;i++){int t=cross[A[i]][z];if(!t){c=0;break;}if(t==2){forced++;c=min(c,7-pc(lo[9+i]));}}
 if(!c||forced+1+pc(M[z])>7)continue;if(!same[z][z])c=min(c,1);slots+=c;sep|=separate[z];}
 if(slots<7||sep!=req)return;
 packs++;edges(lo,hi,free,0);
 }
 void masks(int start,int cost,L need){
 if(tick())return;int k=A.size();
 if(k==7){if(!need&&orb())endpack();return;}
 if(need&~suffix[start])return;
 for(int z=start;z<(int)M.size();z++){int w=pc(M[z]);if(cost+w*(7-k)>budget)break;
 bool ok=true;E(i,M[z])if(available[i]<=reserve[i]){ok=false;break;}if(!ok)continue;
 for(int j:A)if(!same[j][z]){ok=false;break;}if(!ok)continue;
 L nn=need&~separate[z];if(nn&~suffix[z])continue;
 A.push_back(z);
 if((k>=3||orb())&&(!nn||k<6)){E(i,M[z])available[i]--;masks(z,cost+w,nn);E(i,M[z])available[i]++;}
 A.pop_back();if(stop)return;
 }}
 void region(){
 G base=add(R,0);M.clear();maps.clear();A.clear();req=0;fill(reserve,reserve+8,0);
 vector<pair<int,int>>dom;
 int sum=0;for(int i=0;i<8;i++){available[i]=7-pc(R[i]);sum+=available[i];for(int j=0;j<8;j++)if(i!=j&&!(R[i]&~(R[j]|1u<<j))){dom.emplace_back(i,j);reserve[i]=1;if(available[i]<2)return;}}
 budget=sum/2;req=(L(1)<<dom.size())-1;
 for(U x=1;x<256;x++){if(pc(x)>6)continue;G b=add(base,x|256);if(deg(b)<=7&&!path(b,b)&&one(b,Q))M.push_back(x);}
 sort(M.begin(),M.end(),[](U x,U y){return make_pair(pc(x),x)<make_pair(pc(y),y);});
 if(M.empty()||7*pc(M[0])>budget)return;
 int n=M.size();separate.assign(n,0);suffix.assign(n+1,0);
 for(int z=n-1;z>=0;z--){for(int h=0;h<(int)dom.size();h++){auto [i,j]=dom[h];if((M[z]&(1u<<i))&&!(M[z]&(1u<<j)))separate[z]|=L(1)<<h;}suffix[z]=suffix[z+1]|separate[z];}
 if(suffix[0]!=req)return;
 // Backtrack only through permutations preserving degree, Q and assigned adjacency.
 int perm[8]={},id[256];fill(id,id+256,-1);for(int i=0;i<n;i++)id[M[i]]=i;
 auto aut=[&](auto&&self,int i,U used)->void{
 if(i==8){vector<int>p;for(U x:M){U t=0;E(j,x)t|=1u<<perm[j];p.push_back(id[t]);}if(!is_sorted(p.begin(),p.end()))maps.push_back(p);return;}
 E(j,255^used){if(pc(R[i])!=pc(R[j])||((Q>>i)^(Q>>j))%2)continue;
 bool ok=true;for(int k=0;k<i;k++)if(((R[i]>>k)^(R[j]>>perm[k]))&1){ok=false;break;}
 if(ok){perm[i]=j;self(self,i+1,used|(1u<<j));}}};aut(aut,0,0);
 same.assign(n,vector<unsigned char>(n));cross=same;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int e=0;e<2;e++)for(int op=0;op<2;op++){
 G b=op?add(base,0):base;int b0=b.size();b=add(add(b,M[i]|256),M[j]|1u<<(8+op)|U(e)<<b0);
 if(deg(b)<=7&&!path(b,b)&&one(b,Q)){auto&t=op?cross:same;t[i][j]|=1<<e;t[j][i]=t[i][j];}}
 masks(0,0,req);
 }
 void run(const G&a,long long lim){
 R=a;at=nodes;limit=lim;stop=false;
 if(path(a,a)||find(a.begin(),a.end(),0)!=a.end())return;
 for(U r=255;r&&!stop;){Q=comp(a,r);r^=Q;if(pc(Q)>=4&&one(a,Q))region();}
 }
};
int main(){
 set<G>atlas;int n;while(cin>>n){G a(n);for(U&z:a)cin>>z;for(U x=0;x<=127;x++)atlas.insert(can(add(a,x)));}
 if(atlas.size()!=12346)return 2;
 const set<int>counts{7,8,9,10,11,12,15,16};vector<G>todo;
 for(auto&a:atlas){int sum=0;for(U x:a)sum+=pc(x);if(counts.count(sum/2))todo.push_back(a);}
 int initial=todo.size();S s;s.deadline=Clock::now()+chrono::seconds(259);
 for(long long lim:{100000LL,3000000LL,60000000LL,2000000000LL}){
 vector<G>p;int j=0;
 for(;j<(int)todo.size()&&Clock::now()<s.deadline;j++){s.run(todo[j],lim);if(s.stop)p.push_back(todo[j]);}
 p.insert(p.end(),todo.begin()+j,todo.end());todo.swap(p);
 cout<<"limit "<<lim<<" exhausted "<<initial-todo.size()<<"/"<<initial<<" remaining "<<todo.size()<<" exact cores "<<s.tested.size()<<" exit survivors "<<s.live<<endl;
 if(todo.empty()||Clock::now()>=s.deadline)break;}
 if(todo.size()<=100){cout<<"unresolved R(graph6):";for(auto&a:todo)cout<<" "<<g6(a);cout<<endl;}
 cout<<"nodes "<<s.nodes<<" optimistic-edge inputs "<<s.packs<<" leaves "<<s.leaves<<endl;
}
'''
gs=[g for g in nx.graph_atlas_g() if len(g)==7]
data="".join("7 "+" ".join(str(sum(1<<j for j in g[i])) for i in range(7))+"\n" for g in gs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"experiment.cpp";e=Path(t)/"experiment";s.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e.resolve())],input=data,text=True,timeout=281,check=True)
```
