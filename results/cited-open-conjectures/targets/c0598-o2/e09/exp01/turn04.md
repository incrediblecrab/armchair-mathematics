```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Search beyond Petersen extensions: deleting a vertex of a resistant graph
# may give a two-cop graph, which can still have other resistant extensions.
src=r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
using U=uint32_t;using G=vector<U>;
int pc(U s){return __builtin_popcount(s);} int ix(U s){return __builtin_ctz(s);}
#define FOR(j,S) for(U f##j=(S);f##j;f##j&=f##j-1) for(int j=ix(f##j),o##j=1;o##j;o##j=0)
U F(int n){return (1u<<n)-1;}
G add(G a,U x){U b=1u<<a.size();FOR(i,x)a[i]|=b;a.push_back(x);return a;}
int deg(const G&a){int d=0;for(U b:a)d=max(d,pc(b));return d;}
bool fold(const G&a){for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)a.size();j++)if(i!=j&&!(a[i]&~(a[j]|1u<<j)))return true;return false;}
G del(const G&a,int i){G b;for(int j=0;j<(int)a.size();j++)if(j!=i)b.push_back((a[j]&F(i))|((a[j]>>(i+1))<<i));return b;}
U comp(const G&a,U s){U t=s&-s,r=0;while(t){r|=t;U z=0;FOR(i,t)z|=a[i];t=z&s&~r;}return r;}
bool path(const G&a,int i,U u,int k){U t=a[i]&u;if(k==1)return t;FOR(j,t)if(path(a,j,u&~a[i],k-1))return true;return false;}
bool p6(const G&a){for(int i=0;i<(int)a.size();i++)if(path(a,i,F(a.size())^(1u<<i),5))return true;return false;}
G ext(const G&a,int d){
 int n=a.size();U f=F(n),hi=f>>6,usable=f;
 vector<uint64_t>ok(hi+1,~uint64_t(0));static uint64_t bit[6];static bool init=false;
 if(!init){for(int i=0;i<6;i++)for(int j=0;j<64;j++)if(j&(1<<i))bit[i]|=uint64_t(1)<<j;init=true;}
 auto ban=[&](U t,U p){uint64_t m=~uint64_t(0);FOR(j,t&63)m&=p&(1u<<j)?bit[j]:~bit[j];
 U free=hi&~(t>>6);for(U h=free;;h=(h-1)&free){ok[h|(p>>6)]&=~m;if(!h)break;}};
 for(int i=0;i<n;i++)if(pc(a[i])>=d)usable^=1u<<i;
 for(U t=31;t<=f;){U s=t,lo=t&-t,v=t+lo;t=v+(((v^t)/lo)>>2);
 U e=0;bool bad=false;FOR(i,s){int k=pc(a[i]&s);if(k>2){bad=true;break;}if(k<2)e|=1u<<i;}
 if(bad||!e)continue;
 U h=e&-e,c=0;while(h){c|=h;U z=0;FOR(i,h)z|=a[i];h=z&s&~c;}
 if(c==s){FOR(i,e)ban(s,1u<<i);continue;}
 U r=s^c;if(!(e&r)||comp(a,r)!=r)continue;
 FOR(i,c&e)FOR(j,r&e)ban(s,(1u<<i)|(1u<<j));}
 G ans;for(U x=usable;x;x=(x-1)&usable)if(pc(x)<=d&&(ok[x>>6]&(uint64_t(1)<<(x&63))))ans.push_back(x);return ans;
}
bool res(const G&a,U r){
 int n=a.size();U N[25],s[25][25],b[25][25],t[25][25];
 for(int i=0;i<n;i++)N[i]=a[i]|(1u<<i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(s[i][j]=r&~(N[i]|N[j])))return false;
 for(;;){
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];FOR(k,s[i][j])z|=a[k];b[i][j]=b[j][i]=z;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){U z=F(n);FOR(k,N[i])z&=b[k][j];t[i][j]=z;}
 bool change=false;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];FOR(k,N[j])z&=t[i][k];if(!z)return false;change|=z!=s[i][j];s[j][i]=s[i][j]=z;}
 if(!change)return true;}
}
void cr(const G&a,G c,G&best){
 for(size_t p=0;p<c.size();p++){G d;bool ch=false;for(U s:c){if(!(s&(s-1))){d.push_back(s);continue;}U buck[25]={};
 FOR(i,s)buck[pc(a[i]&c[p])]|=1u<<i;int k=0;for(U z:buck)if(z){k++;d.push_back(z);}ch|=k>1;}if(ch){c.swap(d);p=size_t(-1);}}
 int q=-1;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&(q<0||pc(c[i])<pc(c[q])))q=i;
 if(q<0){G v(c.size());for(int i=0;i<(int)c.size();i++)for(int j=0;j<(int)c.size();j++)if(a[ix(c[i])]&c[j])v[i]|=1u<<j;
 if(best.empty()||v<best)best.swap(v);return;}
 U seen=0,s=c[q];FOR(i,s){bool skip=false;FOR(j,seen)if(!((a[i]^a[j])&~((1u<<i)|(1u<<j)))){skip=true;break;}
 if(skip)continue;U b=1u<<i;seen|=b;G d=c;d[q]=b;d.insert(d.begin()+q+1,s^b);cr(a,d,best);}
}
G can(const G&a){G b;cr(a,{F(a.size())},b);return b;}
string g6(const G&a){string s(1,char(63+a.size()));int b=0,k=0;for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++){b=2*b+bool(a[j]&(1u<<i));if(++k==6){s+=char(63+b);b=k=0;}}if(k)s+=char(63+(b<<(6-k)));return s;}
G make(const G&a,const G&m){G b=add(a,0);for(U x:m)b=add(b,x|(1u<<a.size()));return b;}
void exits(const G&a,int d,long long *stats){
 int h=a.size();U f=F(h);G m;
 for(U x:ext(a,d))if(pc(x)<d){G b=make(a,{x});if(!path(b,h,F(b.size())^(1u<<h),5)){stats[1]++;if(res(b,f))m.push_back(x);}}
 stats[0]++;stats[2]+=m.size();int n=m.size();vector<vector<int>> E(n,vector<int>(n));
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){G b=make(a,{m[i],m[j]});if(deg(b)<=d&&!p6(b)){E[i][j]=E[j][i]=1;stats[3]++;}}
 for(int a0=0;a0<n;a0++){
 U x=m[a0];bool ok=false;
 for(U rem=f^x;rem&&!ok;){U c=comp(a,rem);rem^=c;bool all=true;
 FOR(i,x){if(!(a[i]&c))continue;bool has=false;
 for(U rr=c&~a[i];rr&&!has;){U q=comp(a,rr);rr^=q;
 for(int y=0;y<n&&!has;y++)if(E[a0][y]&&(q&m[y])&&!(m[y]&(1u<<i)))
 for(int z=0;z<=y&&!has;z++)if(E[y][z]&&E[a0][z]&&(m[z]&q)&&!(m[z]&(1u<<i))){G b=make(a,{x,m[y],m[z]});has=deg(b)<=d&&!p6(b);}}
 if(!has){all=false;break;}}ok=all;}
 if(ok){stats[4]++;cout<<"EXIT "<<d<<" "<<g6(a)<<" "<<x<<endl;}}
}
int main(){
 map<int,set<G>> known;int h;
 while(cin>>h){G a(h);for(U&z:a)cin>>z;known[h].insert(can(a));}
 set<G>prev;
 for(int n=10;n<=14;n++){
 int d=9;set<G>p=known[n],parents;
 for(const G&a:prev)if(deg(a)<=d){parents.insert(a);for(U x:ext(a,d)){G b=add(a,x);if(res(b,F(n)))p.insert(can(b));}}
 vector<G>queue(p.begin(),p.end());int fresh=0;
 for(size_t j=0;j<queue.size();j++){
 G a=queue[j];
 for(int i=0;i<n;i++){
 G t=can(del(a,i));if(!parents.insert(t).second)continue;
 for(U x:ext(t,d)){G b=add(t,x);if(fold(b)||comp(b,F(n))!=F(n)||!res(b,F(n)))continue;
 G v=can(b);if(p.insert(v).second){queue.push_back(v);fresh++;}}
 }
 }
 int nonfold=0;for(auto&a:p)if(!fold(a)){nonfold++;cout<<"BASE "<<n<<" "<<g6(a)<<"\n";}
 cout<<"n "<<n<<" derived "<<p.size()<<" foldfree "<<nonfold<<" mutation added "<<fresh<<" deletion parents "<<parents.size()<<endl;
 if(n==14){for(int degree:{7,9}){long long s[5]={};for(auto&a:p)if(!fold(a)&&deg(a)<=degree)exits(a,degree,s);
 cout<<"d "<<degree<<" tested singleP6free resistant nonedge exit";for(auto z:s)cout<<" "<<z;cout<<endl;}}
 prev.swap(p);
 }
}
'''
seeds=[nx.petersen_graph()]+[nx.from_graph6_bytes(s) for s in (b"M@Q?wxdXdQtSsTsi?",b"M??HiidpbpvIugyo?")]
inp="".join(str(len(g))+" "+" ".join(str(sum(1<<j for j in g[i])) for i in range(len(g)))+"\n" for g in seeds)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(s),"-o",str(e)],check=True)
    try: subprocess.run([str(e.resolve())],input=inp,text=True,timeout=281,check=True)
    except subprocess.TimeoutExpired: print("Time limit; only completed counts apply.")
```
