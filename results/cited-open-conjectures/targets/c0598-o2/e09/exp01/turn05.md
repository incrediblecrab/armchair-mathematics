```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Recover the missing small resistant roots by two-vertex replacement.
# Only a match to a supplied census count certifies exhaustion.
seeds = r"""I@OZCMgs?
MKN???@?gE@~S}g}?
MBj@IQOHYTqZFwww?
M??GhLXYbgRJiilK?
M?TclOTIaFpe{B{K?
M??GiqWYjhTXlSxw?
M??GaMXYjhTXlS~_?
M?CaYiLdbPuXyS{g?
M??HiidpbpvIugyo?
M?KqIPRWsirQhXii?
M?CaYhg[CZquiskw?
M?CPHPDQdivSs{zK?
M?CPHPDQcfte|S}g?
M??G`SsXdow|u[~_?
M_C_X`L[cmTWtLyM?
M@Q?wxdXdQtSsTsi?
M@Q?x\UX[otDsQw`_
M@Q?xXTXcqtSsTwi?
M?Ca?\pdlTYhyS~_?""".splitlines()
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
using U=uint32_t;using G=vector<U>;
int pc(U x){return __builtin_popcount(x);}int ix(U x){return __builtin_ctz(x);}
#define EACH(i,S) for(U f##i=(S);f##i;f##i&=f##i-1)for(int i=ix(f##i),o##i=1;o##i;o##i=0)
U F(int n){return (1u<<n)-1;}
G add(G a,U x){U b=1u<<a.size();EACH(i,x)a[i]|=b;a.push_back(x);return a;}
G del(const G&a,int i){G b;for(int j=0;j<(int)a.size();j++)if(i!=j)b.push_back((a[j]&F(i))|((a[j]>>(i+1))<<i));return b;}
U comp(const G&a,U s){U f=s&-s,c=0;while(f){c|=f;U z=0;EACH(i,f)z|=a[i];f=z&s&~c;}return c;}
int deg(const G&a){int k=0;for(U x:a)k=max(k,pc(x));return k;}
bool must(const G&a,U&on,U&off){
 for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)a.size();j++)if(i!=j&&!(a[i]&~(a[j]|(1u<<j)))){on|=1u<<i;off|=1u<<j;if(on&off)return false;}
 return true;
}
bool fold(const G&a){U on=0,off=0;must(a,on,off);return on;}
bool res(const G&a,U r){
 int n=a.size();U N[25],s[25][25],b[25][25],t[25][25];
 for(int i=0;i<n;i++)N[i]=a[i]|(1u<<i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(s[i][j]=r&~(N[i]|N[j])))return false;
 for(;;){
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];EACH(k,s[i][j])z|=a[k];b[i][j]=b[j][i]=z;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){U z=F(n);EACH(k,N[i])z&=b[k][j];t[i][j]=z;}
 bool change=false;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];EACH(k,N[j])z&=t[i][k];if(!z)return false;change|=z!=s[i][j];s[j][i]=s[i][j]=z;}
 if(!change)return true;}
}
void cr(const G&a,G c,G&best){
 for(size_t p=0;p<c.size();p++){G d;bool ch=false;for(U s:c){if(!(s&(s-1))){d.push_back(s);continue;}U buck[25]={};
 EACH(i,s)buck[pc(a[i]&c[p])]|=1u<<i;int k=0;for(U z:buck)if(z){k++;d.push_back(z);}ch|=k>1;}if(ch){c.swap(d);p=size_t(-1);}}
 int q=-1;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&(q<0||pc(c[i])<pc(c[q])))q=i;
 if(q<0){G v(c.size());for(int i=0;i<(int)c.size();i++)for(int j=0;j<(int)c.size();j++)if(a[ix(c[i])]&c[j])v[i]|=1u<<j;
 if(best.empty()||v<best)best.swap(v);return;}
 U seen=0,s=c[q];EACH(i,s){bool skip=false;EACH(j,seen)if(!((a[i]^a[j])&~((1u<<i)|(1u<<j)))){skip=true;break;}
 if(skip)continue;U b=1u<<i;seen|=b;G d=c;d[q]=b;d.insert(d.begin()+q+1,s^b);cr(a,d,best);}
}
G can(const G&a){G b;cr(a,{F(a.size())},b);return b;}
string g6(const G&a){string s(1,char(63+a.size()));int b=0,k=0;for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++){b=2*b+bool(a[j]&(1u<<i));if(++k==6){s+=char(63+b);b=k=0;}}if(k)s+=char(63+(b<<(6-k)));return s;}
bool dfs(const G&a,int i,U u,int k){U t=a[i]&u;if(k==1)return t;EACH(j,t)if(dfs(a,j,u&~a[i],k-1))return true;return false;}
bool path(const G&a){for(int i=0;i<(int)a.size();i++)if(dfs(a,i,F(a.size())^(1u<<i),5))return true;return false;}
G ext(const G&a,int d,U on=0,U off=0){
 int n=a.size();U f=F(n),hi=f>>6,usable=f&~off;
 for(int i=0;i<n;i++)if(pc(a[i])>=d)usable&=~(1u<<i);
 if((on&~usable)||pc(on)>d)return {};
 vector<uint64_t>ok(hi+1,~uint64_t(0));static uint64_t bit[6];static bool init=false;
 if(!init){for(int i=0;i<6;i++)for(int j=0;j<64;j++)if(j&(1<<i))bit[i]|=uint64_t(1)<<j;init=true;}
 auto ban=[&](U t,U p){uint64_t m=~uint64_t(0);EACH(j,t&63)m&=p&(1u<<j)?bit[j]:~bit[j];
 U free=hi&~(t>>6);for(U h=free;;h=(h-1)&free){ok[h|(p>>6)]&=~m;if(!h)break;}};
 for(U t=31;t<=f;){U s=t,lo=t&-t,v=t+lo;t=v+(((v^t)/lo)>>2);
 U e=0;bool bad=false;EACH(i,s){int k=pc(a[i]&s);if(k>2){bad=true;break;}if(k<2)e|=1u<<i;}
 if(bad||!e)continue;
 U h=e&-e,c=0;while(h){c|=h;U z=0;EACH(i,h)z|=a[i];h=z&s&~c;}
 if(c==s){EACH(i,e)ban(s,1u<<i);continue;}
 U r=s^c;if(!(e&r)||comp(a,r)!=r)continue;
 EACH(i,c&e)EACH(j,r&e)ban(s,(1u<<i)|(1u<<j));}
 G ans;U free=usable&~on;for(U v=free;;v=(v-1)&free){U x=v|on;if(x&&pc(x)<=d&&(ok[x>>6]&(uint64_t(1)<<(x&63))))ans.push_back(x);if(!v)break;}return ans;
}
G make(const G&a,const G&m){G b=add(a,0);for(U x:m)b=add(b,x|(1u<<a.size()));return b;}
void exits(const G&a,int d,array<long long,6>&s){
 int h=a.size();U f=F(h);G m;
 for(U x:ext(a,d))if(pc(x)<d){G b=make(a,{x});if(!dfs(b,h,F(b.size())^(1u<<h),5)){s[1]++;if(res(b,f))m.push_back(x);}}
 s[0]++;s[2]+=m.size();int n=m.size();vector<vector<int>> E(n,vector<int>(n));
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){G b=make(a,{m[i],m[j]});if(deg(b)<=d&&!path(b)){E[i][j]=E[j][i]=1;s[3]++;}}
 for(int a0=0;a0<n;a0++){
 U x=m[a0];bool ok=false;
 for(U rem=f^x;rem&&!ok;){U c=comp(a,rem);rem^=c;bool all=true;
 EACH(i,x){if(!(a[i]&c))continue;bool has=false;
 for(U rr=c&~a[i];rr&&!has;){U q=comp(a,rr);rr^=q;
 for(int y=0;y<n&&!has;y++)if(E[a0][y]&&(q&m[y])&&!(m[y]&(1u<<i)))
 for(int z=0;z<=y&&!has;z++)if(E[y][z]&&E[a0][z]&&(m[z]&q)&&!(m[z]&(1u<<i))){G b=make(a,{x,m[y],m[z]});has=deg(b)<=d&&!path(b);}}
 s[4]+=has;if(!has){all=false;break;}}ok=all;}
 if(ok){s[5]++;cout<<"EXIT "<<d<<" "<<g6(a)<<" "<<x<<endl;}}
}
int main(){
 map<int,set<G>> known;int h;
 while(cin>>h){G a(h);for(U&z:a)cin>>z;known[h].insert(can(a));}
 // Downward discovery is not assumed to be complete.
 for(int n=14;n>10;n--)for(const G&a:known[n])for(int i=0;i<n;i++){G b=del(a,i);if(comp(b,F(n-1))==F(n-1)&&res(b,F(n-1)))known[n-1].insert(can(b));}
 int targets[]={1,2,15,84,29};set<G>prev;
 auto start=chrono::steady_clock::now();
 for(int n=10;n<=14;n++){
 int d=n-5;set<G> p=known[n];for(const G&a:prev)if(deg(a)<=d)for(U x:ext(a,d)){G b=add(a,x);if(res(b,F(n)))p.insert(can(b));}
 int ff=0;for(auto&a:p)ff+=!fold(a);
 auto done=[&](){return (n==14?ff:(int)p.size())>=targets[n-10];};
 vector<G>queue(p.begin(),p.end());
 stable_sort(queue.begin(),queue.end(),[](const G&a,const G&b){return fold(a)<fold(b);});
 set<G>base,parents;long long finaltested=0;
 for(size_t t=0;t<queue.size()&&!done();t++){
 G a=queue[t];
 for(int i=0;i<n&&!done();i++)for(int j=0;j<i&&!done();j++){
 G b=can(del(del(a,i),j));if(!base.insert(b).second)continue;
 for(U y:ext(b,d)){
 G c=add(b,y);U on=0,off=0;if(!must(c,on,off))continue;
 if(!parents.insert(can(c)).second)continue;
 for(U z:ext(c,d,on,off)){
 G e=add(c,z);if(fold(e)||comp(e,F(n))!=F(n))continue;finaltested++;
 if(res(e,F(n))){G k=can(e);if(p.insert(k).second){ff++;queue.push_back(k);cout<<"NEW "<<n<<" "<<g6(k)<<" ff="<<ff<<endl;if(done())break;}}
 }
 if(done())break;
 }
 if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){cout<<"internal time limit"<<endl;goto finish;}
 }
 }
 finish:
 cout<<"n "<<n<<" total "<<p.size()<<" foldfree "<<ff<<" censusMatch "<<done()<<" doubleDel "<<base.size()<<" parents "<<parents.size()<<" foldfreeTested "<<finaltested<<endl;
 for(auto&a:p)if(!fold(a))cout<<"ROOT "<<g6(a)<<endl;
 if(n==14){for(int d:{7,9}){array<long long,6>s{};for(auto&a:p)if(!fold(a)&&deg(a)<=d)exits(a,d,s);
 cout<<"d "<<d<<" cores P6single resistant nonedge witnessedI exitX";for(auto z:s)cout<<" "<<z;cout<<endl;}}
 prev.swap(p);
 }
}
'''
graphs = [nx.from_graph6_bytes(s.encode()) for s in seeds]
inp = "".join(str(len(g))+" "+" ".join(str(sum(1<<j for j in g[i])) for i in range(len(g)))+"\n" for g in graphs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"experiment.cpp"; e=Path(t)/"experiment"; s.write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(s),"-o",str(e)],check=True)
    try: subprocess.run([str(e.resolve())],input=inp,text=True,timeout=281,check=True)
    except subprocess.TimeoutExpired: print("Time limit; only printed results count.")
```
