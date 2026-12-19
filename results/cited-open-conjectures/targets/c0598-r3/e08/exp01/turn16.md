```python
from itertools import combinations
import os, shutil, subprocess, tempfile

# Continue both outer degree branches by exact one-vertex extension.
# At orders 13 and 14 add the hard residuals that skip a hard parent.
# Keep the degree-6 and degree-7 ledgers separate at the next layers.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using G=vector<int>;
using U=unsigned long long;
using K=__uint128_t;
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
G grow(G a,int s){int n=a.size();a.push_back(s);for(;s;s&=s-1)a[ix(s)]|=1<<n;return a;}
int delta(const G&a){int d=0;for(int u:a)d=max(d,pc(u));return d;}
bool conn(const G&a){int c=1,p=0;while(c!=p){p=c;for(int s=p;s;s&=s-1)c|=a[ix(s)];}return pc(c)==(int)a.size();}
K canon(const G&a,G cells){
 for(;;){G ref;
 for(int C:cells){
  if(!(C&(C-1))){ref.push_back(C);continue;}
  map<K,int> groups;
  for(int s=C;s;s&=s-1){int i=ix(s);K k=0;for(int D:cells)k=(k<<5)|pc(a[i]&D);groups[k]|=1<<i;}
  for(auto kv:groups)ref.push_back(kv.second);
 }if(ref.size()==cells.size())break;cells.swap(ref);}
 int at=-1;
 for(int i=0;i<(int)cells.size();++i)if(pc(cells[i])>1&&(at<0||pc(cells[i])<pc(cells[at])))at=i;
 if(at<0){K k=0;for(int i=1;i<(int)cells.size();++i)for(int j=0;j<i;++j)k=2*k+bool(a[ix(cells[i])]&cells[j]);return k;}
 K best=~K(0);int tried=0,C=cells[at];
 for(int s=C;s;s&=s-1){int b=s&-s,i=ix(b);bool twin=false;
  for(int t=tried;t;t&=t-1)if(!((a[i]^a[ix(t)])&~(b|(t&-t)))){twin=true;break;}
  if(twin)continue;tried|=b;G next=cells;next[at]=b;next.insert(next.begin()+at+1,C^b);
  best=min(best,canon(a,next));}return best;
}
K key(const G&a){return canon(a,{(1<<(int)a.size())-1});}
U cube[64][64];
vector<U> rowtable(const G&a,bool pendant){
 int n=a.size(),F=(1<<n)-1;vector<U> ok((F+1)/64,~U(0));
 for(int z=1;z<=F;++z){int k=pc(z);if(k!=5&&!(pendant&&k==4))continue;
  int deg=0;bool valid=true;for(int t=z;t;t&=t-1){int d=pc(a[ix(t)]&z);if(d>2){valid=false;break;}deg+=d;}
  if(!valid||(k==4?deg!=6:(deg!=6&&deg!=8)))continue;
  int ends[2]={},num=0;
  for(int left=z;left;){if(num==2){num=3;break;}int c=left&-left,p=0;
   while(c!=p){p=c;for(int t=p;t;t&=t-1)c|=a[ix(t)]&left;}
   left&=~c;for(int t=c;t;t&=t-1)if(pc(a[ix(t)]&c)<=1)ends[num]|=t&-t;++num;}
  if(num>(k==4?1:2))continue;
  auto reject=[&](int pat){U m=~cube[z&63][pat&63];int free=(F^z)>>6,s=free;
   do{ok[(pat>>6)|s]&=m;if(!s)break;s=(s-1)&free;}while(true);};
  for(int x=ends[0];x;x&=x-1)if(num==1)reject(x&-x);else for(int y=ends[1];y;y&=y-1)reject((x&-x)|(y&-y));
 }return ok;
}
bool trap(const G&a,int U0){
 int n=a.size(),cl[20],T[20][20],Q[20][20],I[20][20],tab[5][16]={};
 for(int i=0;i<n;++i)cl[i]=a[i]|(1<<i);
 for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=U0&~(cl[i]|cl[j]);if(!u)return false;T[i][j]=T[j][i]=u;}
 int chunks=(n+3)/4;
 for(int h=0;h<chunks;++h)for(int s=1;s<16;++s){int j=4*h+ix(s);tab[h][s]=tab[h][s&(s-1)]|(j<n?cl[j]:0);}
 for(;;){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int s=T[i][j],u=0;
  for(int h=0;h<chunks;++h,s>>=4)u|=tab[h][s&15];Q[i][j]=Q[j][i]=u&U0;}
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){int u=U0;for(int s=cl[i];s&&u;s&=s-1)u&=Q[ix(s)][j];I[i][j]=u;}
  bool change=false;
  for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=T[i][j];for(int s=cl[j];s&&u;s&=s-1)u&=I[i][ix(s)];
   if(!u)return false;change|=T[i][j]!=u;T[i][j]=T[j][i]=u;}if(!change)return true;
 }
}
map<K,G> layer(const map<K,G>&parents,int d,bool raw=false){
 map<K,G> out;long long tests=0,live=0;
 for(auto&kv:parents){const G&a=kv.second;if(delta(a)>d)continue;auto ok=rowtable(a,false);int n=a.size(),F=(1<<n)-1,allow=0;
  for(int i=0;i<n;++i)if(pc(a[i])<d)allow|=1<<i;
  for(int s=allow;;s=(s-1)&allow){if(pc(s)<=d&&((ok[s>>6]>>(s&63))&1)){
   G g=grow(a,s);if(raw||conn(g)){++tests;if(raw||trap(g,(F<<1)|1)){++live;out.emplace(key(g),g);}}}
   if(!s)break;}
 }printf("extension n=%zu cap=%d tests=%lld positive=%lld iso=%zu\n",parents.begin()->second.size()+1,d,tests,live,out.size());fflush(stdout);
 return out;
}
void census(const map<K,G>&graphs,int d){
 map<int,int> hist;long long legal=0,live=0,cert=0;int opened=0;
 for(auto&kv:graphs){const G&a=kv.second;int n=a.size(),F=(1<<n)-1,allow=0;auto ok=rowtable(a,true);
  for(int i=0;i<n;++i)if(pc(a[i])<d)allow|=1<<i;
  G S;for(int s=allow;s;s=(s-1)&allow){if(pc(s)>=d||!((ok[s>>6]>>(s&63))&1))continue;++legal;
   if(trap(grow(a,s),F)){++live;S.push_back(s);}}
  ++hist[S.size()];if(S.empty())continue;bool done=false;
  for(int z=1;z<=F&&!done;++z){int c=0;for(int t=z;t;t&=t-1)c+=d-pc(a[ix(t)]);
   if(c>=d*pc(z))continue;bool all=true;for(int s:S)if(d*pc(s&z)<=c){all=false;break;}if(all){++cert;done=true;}}
  if(!done){++opened;printf("OPEN d=%d R",d);for(int v:a)printf(" %d",v);printf(" rows");sort(S.begin(),S.end());for(int s:S)printf(" %d",s);puts("");fflush(stdout);}
 }
 printf("outer d=%d legal=%lld live=%lld capacity_certificates=%lld open=%d hist",d,legal,live,cert,opened);
 for(auto kv:hist)printf(" %d:%d",kv.first,kv.second);puts("");fflush(stdout);
}
int main(){
 for(int z=0;z<64;++z)for(int j=0;j<64;++j)cube[z][z&j]|=U(1)<<j;
 map<int,vector<G>> extra;int n;
 while(scanf("%d",&n)==1){G a(n);for(int &x:a)if(scanf("%d",&x)!=1)return 2;extra[n].push_back(a);}
 map<K,G> P;for(auto&a:extra[10])P.emplace(key(a),a);
 for(int N=11;N<=15;++N){int d=min(10,22-N);P=layer(P,d,N==11);
  for(auto&a:extra[N])P.emplace(key(a),a);
  printf("all supplied n=%d count=%zu\n",N,P.size());fflush(stdout);
  if(N==14){map<K,G> missing;for(auto&a:extra[14])missing.emplace(key(a),a);census(missing,8);}
  if(N==15)census(P,7);
 }
 auto Q=layer(P,6);census(Q,6);
}
'''
pairs=list(combinations(range(5),2))
P=tuple(sum(1<<j for j,b in enumerate(pairs) if set(a).isdisjoint(b)) for a in pairs)
extra=[P,
 (1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
 (674,2309,1546,2196,808,3089,3968,1097,1106,85,484,106),
 (674,2309,1546,2196,808,3089,3968,1353,1234,85,484,106),
 (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
 (354,1541,2314,596,1320,2577,3081,3840,149,170,210,228),
 (1920,3680,3408,2224,5644,5386,4230,73,6181,6163,55,782,880),
 (2466,5381,6794,3348,4520,7697,8064,1109,603,356,234,109,118),
 (1442,4613,3082,4500,1576,6161,8064,2121,585,2386,85,740,106),
 (682,5509,6666,3349,4520,7697,8064,2131,602,357,106,236,118),
 (1450,4869,7178,2581,4904,7185,8064,1345,2259,1114,741,364,118),
 (1450,4869,7178,2709,4904,7185,8064,4169,2131,1114,613,364,246),
 (1458,6661,5386,2740,4873,7177,8064,73,2133,1114,613,362,118),
 (1826,2373,4618,1044,2344,4689,7202,7936,4243,2213,201,722,484),
 (866,3077,4618,1364,2600,5137,6153,7936,137,149,170,210,228),
 (2914,9477,6666,9044,3368,12817,15369,16128,4251,1197,722,213,484,234),
 (2914,9477,6666,9044,3368,12817,15369,16128,4251,1197,4818,213,1508,234)]
data="".join(" ".join(map(str,(len(a),*a)))+"\n" for a in extra)
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"layers.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"layers")
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",path,"-o",exe],check=True)
    try:
        log=subprocess.check_output([exe],input=data,text=True,timeout=281)
    except subprocess.TimeoutExpired as e:
        log=(e.stdout or b"").decode()
        print("TIME LIMIT: only completed ledgers are exhaustive")
    print(log)
```
