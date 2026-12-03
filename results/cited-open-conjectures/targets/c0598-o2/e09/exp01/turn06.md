```python
from pathlib import Path
import tempfile, subprocess
import networkx as nx

# Rebuild the small resistant roots independently. In a fold-free core B,
# fix a maximum-degree vertex b. Every satellite meets R=B-N[b], R has
# no isolates, and some component of R must evade one mobile cop with b fixed.
# Enumerate R up to isomorphism, then install satellites in mask order.
cpp=r'''
#include <algorithm>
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
U comp(const G&a,U s){U f=s&-s,c=0;while(f){c|=f;U z=0;EACH(i,f)z|=a[i];f=z&s&~c;}return c;}
int deg(const G&a){int k=0;for(U x:a)k=max(k,pc(x));return k;}
bool dominated(const G&a,int i){for(int j=0;j<(int)a.size();j++)if(i!=j&&!(a[i]&~(a[j]|(1u<<j))))return true;return false;}
bool fold(const G&a){for(int i=0;i<(int)a.size();i++)if(dominated(a,i))return true;return false;}
bool dfs(const G&a,int i,U u,int k){U z=a[i]&u;if(k==1)return z;EACH(j,z)if(dfs(a,j,u&~a[i],k-1))return true;return false;}
bool p6(const G&a){for(int i=0;i<(int)a.size();i++)if(dfs(a,i,F(a.size())^(1u<<i),5))return true;return false;}
bool res1(const G&a,U r){
 int n=a.size();U N[25],s[25],t[25];
 for(int i=0;i<n;i++){N[i]=a[i]|(1u<<i);if(!(s[i]=r&~N[i]))return false;}
 for(;;){for(int i=0;i<n;i++){U z=s[i];EACH(j,s[i])z|=a[j];t[i]=z;}
 bool ch=false;for(int i=0;i<n;i++){U z=s[i];EACH(j,N[i])z&=t[j];if(!z)return false;ch|=s[i]!=z;s[i]=z;}
 if(!ch)return true;}
}
bool res2(const G&a){
 int n=a.size();U N[25],s[25][25],b[25][25],t[25][25],r=F(n);
 for(int i=0;i<n;i++)N[i]=a[i]|(1u<<i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(s[i][j]=r&~(N[i]|N[j])))return false;
 for(;;){for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];EACH(k,s[i][j])z|=a[k];b[i][j]=b[j][i]=z;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){U z=r;EACH(k,N[i])z&=b[k][j];t[i][j]=z;}
 bool ch=false;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U z=s[i][j];EACH(k,N[j])z&=t[i][k];if(!z)return false;ch|=z!=s[i][j];s[j][i]=s[i][j]=z;}
 if(!ch)return true;}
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
using Clock=chrono::steady_clock;
map<pair<int,int>,set<G>> atl;
const set<G>& atlas(int r,int d){
 auto key=make_pair(r,d);if(atl.count(key))return atl.at(key);
 auto&v=atl[key];
 if(r<=7){for(const G&a:atl.at({r,99}))if(deg(a)<=d&&!p6(a))v.insert(a);return v;}
 for(const G&a:atlas(r-1,d)){
 U u=F(r-1);for(int i=0;i<r-1;i++)if(pc(a[i])>=d)u^=1u<<i;
 for(U x=u;;x=(x-1)&u){if(pc(x)<=d){G b=add(a,x);if(!p6(b))v.insert(can(b));}if(!x)break;}
 }
 return v;
}
struct Search{
 int n,d,r;U f;G M,reg;set<G>roots;long long calls=0,leaves=0,checked=0;bool stopped=false;Clock::time_point end;
 bool hard(const G&a){for(U q:reg)if(res1(a,q))return true;return false;}
 void go(const G&a,int start,int k){
 if(stopped)return;if((++calls%1024)==0&&Clock::now()>end){stopped=true;return;}
 if(k==d){leaves++;if(!fold(a)&&comp(a,F(n))==F(n)&&res2(a)){
 G b=can(a);if(roots.insert(b).second)cout<<"ROOT "<<n<<" "<<d<<" "<<g6(b)<<endl;
 }return;}
 U sat=0;for(int i=0;i<(int)a.size();i++)if(pc(a[i])>=d){sat|=1u<<i;if(dominated(a,i))return;}
 U edge=F(k) & ~(sat>>(r+1));
 for(int j=start;j<(int)M.size();j++){
 U x=M[j];if(x&sat)continue;
 for(U e=edge;;e=(e-1)&edge){
 if(1+pc(x)+pc(e)<=d){
 G b=add(a,x|(1u<<r)|(e<<(r+1)));
 if(!p6(b)&&hard(b))go(b,j,k+1);
 }
 if(!e||stopped)break;
 }if(stopped)return;
 }
 }
 void run(int N,int D,double sec){
 n=N;d=D;r=n-1-d;f=F(r);end=Clock::now()+chrono::milliseconds(int(sec*1000));
 const auto&list=atlas(r,d);
 for(const G&a:list){
 if(Clock::now()>end){stopped=true;break;}checked++;
 if(find(a.begin(),a.end(),0)!=a.end())continue;
 reg.clear();for(U s=f;s;){U c=comp(a,s);s^=c;if(pc(c)>=4&&res1(a,c))reg.push_back(c);}
 if(reg.empty())continue;
 M.clear();U u=f;for(int i=0;i<r;i++)if(pc(a[i])>=d)u^=1u<<i;
 G b=add(a,0);
 for(U x=u;x;x=(x-1)&u)if(pc(x)<d){G c=add(b,x|(1u<<r));if(!p6(c)&&hard(c))M.push_back(x);}
 if(!M.empty())go(b,0,0);
 if(stopped)break;
 }
 cout<<"branch "<<n<<" "<<d<<" Rtested "<<checked<<"/"<<list.size()<<" nodes "<<calls<<" leaves "<<leaves<<" roots "<<roots.size()<<" complete "<<!stopped<<endl;
 }
};
int main(){
 int k;while(cin>>k){G a(k);for(U&z:a)cin>>z;atl[{k,99}].insert(a);}
 auto start=Clock::now();
 for(int n:{12,13,14,15,16,17}){
 for(int d=3;d<=min(9,n-5);d++){
 if(n-1-d>9||(n-1-d==9&&d>4))continue;
 double left=263-chrono::duration<double>(Clock::now()-start).count();if(left<1)return 0;
 Search t;t.run(n,d,min(left,n==12?9.:n==13?8.:6.));
 }}
}
'''
gs=[g for g in nx.graph_atlas_g() if 4<=len(g)<=7]
data="".join(str(len(g))+" "+" ".join(str(sum(1<<j for j in g[i])) for i in range(len(g)))+"\n" for g in gs)
with tempfile.TemporaryDirectory(dir=".") as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(s),"-o",str(e)],check=True)
    try: subprocess.run([str(e.resolve())],input=data,text=True,timeout=281,check=True)
    except subprocess.TimeoutExpired: print("Time limit; only complete=1 branches are exhaustive.")
```
