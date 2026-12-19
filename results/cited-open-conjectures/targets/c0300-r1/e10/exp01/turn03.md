```python
from pathlib import Path
import tempfile, subprocess, time, hashlib
import numpy as np

start = time.monotonic()
work = Path("/home/runner/work/_temp/w/portlaw15-16-9vggfcbm")
sizes = {15: 270711, 16: 1003690}
have = all((work/f"level{n}.bin").is_file() and
           (work/f"level{n}.bin").stat().st_size == 32*s for n,s in sizes.items())
if not have:
    work = Path(tempfile.mkdtemp(prefix="port-census-", dir=".")).resolve()
print("Workspace:", work, "reusing census:", have, flush=True)

if not have:
    gen = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <unordered_set>
#include <vector>
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
using namespace std;
using M=unsigned;using U=uint64_t;using G=array<uint16_t,16>;
int pc(M a){return __builtin_popcount(a);} int ix(M a){return __builtin_ctz(a);}
M bt(int i){return 1u<<i;}
void edge(G&g,int u,int v){g[u]|=bt(v);g[v]|=bt(u);}
struct Key{U l,h; bool operator==(Key b)const{return l==b.l&&h==b.h;}};
struct Hash{size_t operator()(Key a)const{U x=a.l+0x9e3779b97f4a7c15ull*(1+a.h);
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}};
struct Part{M c[16];int k;};
void canon(const G&g,Part p,M split,Key&best){
 M queue[17]={split};int end=1;
 for(int q=0;q<end;q++)for(int i=0;i<p.k;i++){
  M c=p.c[i];if(!(c&(c-1)))continue;M v[4]={},s[4];int k=0,large=0;
  for(M a=c;a;a&=a-1)v[pc(g[ix(a)]&queue[q])]|=a&-a;
  for(M a:v)if(a){s[k]=a;if(k&&pc(a)>pc(s[large]))large=k;k++;}
  if(k==1)continue;
  move_backward(p.c+i+1,p.c+p.k,p.c+p.k+k-1);
  for(int j=0;j<k;j++){p.c[i+j]=s[j];if(j!=large)queue[end++]=s[j];}
  p.k+=k-1;i+=k-1;
 }
 int t=-1,bsize=17;
 for(int i=0;i<p.k;i++){int k=pc(p.c[i]);if(k>1&&k<bsize){bsize=k;t=i;}}
 if(t<0){
  int pos[16];Key a{0,0};for(int i=0;i<p.k;i++)pos[ix(p.c[i])]=i;
  for(int i=0;i<p.k;i++){int v=ix(p.c[i]);
   for(M s=g[v]&(bt(v)-1);s;s&=s-1){int j=pos[ix(s)],m=max(i,j),z=m*(m-1)/2+min(i,j);
    (z<64?a.l:a.h)|=U(1)<<(z%64);}}
  if(a.h<best.h||(a.h==best.h&&a.l<best.l))best=a;return;
 }
 M cell=p.c[t],tried=0;
 for(M s=cell;s;s&=s-1){M v=s&-s;bool twin=false;
  for(M z=tried;z;z&=z-1){M w=z&-z;if(!((g[ix(v)]^g[ix(w)])&~(v|w))){twin=true;break;}}
  if(twin)continue;tried|=v;Part f=p;move_backward(f.c+t+1,f.c+f.k,f.c+f.k+1);
  f.k++;f.c[t]=v;f.c[t+1]=cell^v;canon(g,f,v,best);
 }
}
bool planar(G g,int n){
 M live=bt(n)-1;for(bool change=true;change;){change=false;
  for(M s=live;s;s&=s-1){int v=ix(s);M a=g[v];if(pc(a)>2)continue;
   for(M r=a;r;r&=r-1)g[ix(r)]&=~bt(v);
   if(pc(a)==2)edge(g,ix(a),ix(a&(a-1)));live^=bt(v);change=true;
  }}
 if(pc(live)<=4)return true;
 boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS> h(n);
 for(M s=live;s;s&=s-1){int v=ix(s);for(M r=g[v]&(bt(v)-1);r;r&=r-1)boost::add_edge(ix(r),v,h);}
 return boost::boyer_myrvold_planarity_test(h);
}
vector<G>L[17];unordered_set<Key,Hash>seen;int n;
void put(G g,bool safe){Part p{};p.k=1;p.c[0]=bt(n)-1;Key key{~U(0),~U(0)};
 canon(g,p,p.c[0],key);if(seen.insert(key).second&&(safe||planar(g,n)))L[n].push_back(g);}
pair<M,M> prof(const G&g,int k){M p=0,l=0;
 for(int i=0;i<k;i++){int d=pc(g[i]);if(d<3)p|=bt(i);if(d==1)l|=bt(i);}return {p,l};}
int main(){L[1].push_back(G{});for(n=2;n<=16;n++){seen.clear();
 for(auto&g:L[n-1]){auto [p,l]=prof(g,n-1);
  for(M a=p;a;a&=a-1){G h=g;edge(h,ix(a),n-1);put(h,true);}
  if(pc(l)<=2)for(M a=p;a;a&=a-1){int v=ix(a);for(M b=(a&(a-1))&~g[v];b;b&=b-1){
   int w=ix(b);if(l&~(bt(v)|bt(w)))continue;G h=g;edge(h,v,n-1);edge(h,w,n-1);put(h,false);}}
  if(!l&&pc(p)==3&&!(n%2)){bool ok=true;G h=g;
   for(M a=p;a;a&=a-1){if(g[ix(a)]&p)ok=false;edge(h,ix(a),n-1);}if(ok)put(h,false);}
 }
 for(int i=2;i<=n-1-i;i++){int j=n-1-i;
  for(size_t x=0;x<L[i].size();x++){const G&g=L[i][x];auto[p,l]=prof(g,i);
   if(pc(l)>1||!p)continue;if(l)p=l;
   for(size_t y=(i==j?x:0);y<L[j].size();y++){const G&h=L[j][y];auto[q,m]=prof(h,j);
    if(pc(m)>1||!q)continue;if(m)q=m;G f=g;for(int z=0;z<j;z++)f[i+z]=h[z]<<i;
    for(M a=p;a;a&=a-1)for(M b=q;b;b&=b-1){G t=f;edge(t,n-1,ix(a));edge(t,n-1,i+ix(b));put(t,true);}
   }}}
 if(n>=14){cerr<<"regenerated "<<n<<": "<<L[n].size()<<endl;
  if(L[n].size()!=(n==14?75345:n==15?270711:1003690))return 2;
  ofstream out("level"+to_string(n)+".bin",ios::binary);
  out.write((const char*)L[n].data(),32*L[n].size());if(!out)return 3;}
}}
'''
    (work/"regen.cpp").write_text(gen)
    subprocess.run(["c++","-std=c++17","-O3","-march=native","regen.cpp","-o","regen"],
                   cwd=work,check=True)
    subprocess.run(["./regen"],cwd=work,check=True)

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t; using M=unsigned; using D=array<U,16>;
int pc(M x){return __builtin_popcount(x);} int ix(M x){return __builtin_ctz(x);}
M bt(int i){return 1u<<i;} U ub(int i){return U(1)<<i;}
int maskv[56],id[256],trans[64][56]; U ok[2][56]{},rep[64]{};
void init(){
 int k=0;for(int x=0;x<256;x++)if(pc(x)==3){id[x]=k;maskv[k++]=x;}
 for(int j=0;j<56;j++)for(int i=0;i<56;i++){
  int s=pc(maskv[i]&maskv[j]);if(s==0)ok[0][j]|=ub(i);if(s==1||s==2)ok[1][j]|=ub(i);
 }
 vector<vector<int>> states{{7,56,192}};map<vector<int>,int> reg{{states[0],0}};
 for(int s=0;s<(int)states.size();s++)for(int j=0;j<56;j++){
  bool canonical=true;vector<int> f;
  for(int group:states[s]){
   int take=group&maskv[j],omit=group^take;
   if(omit&&(omit&-omit)<take)canonical=false;
   if(take)f.push_back(take);if(omit)f.push_back(omit);
  }
  if(!canonical)continue;
  sort(f.begin(),f.end());auto [it,newstate]=reg.emplace(f,states.size());
  if(newstate)states.push_back(f);
  rep[s]|=ub(j);trans[s][j]=it->second;
 }
 if(states.size()!=50){cerr<<"unexpected stabilizer count "<<states.size()<<endl;exit(4);}
}
int n,budget,rankv[16];M adj[16],pairv[16];unsigned char cert[16];
bool dfs(const D&d,M remaining,int state){
 if(!remaining)return true;
 if(--budget<0)return false;
 int u=-1,best=999999;U opts=0;
 for(M a=remaining;a;a&=a-1){
  int v=ix(a);U choices=d[v]&rep[state];
  if(!choices)return false;
  int score=128*__builtin_popcountll(choices)-rankv[v];
  if(score<best){best=score;u=v;opts=choices;}
 }
 M rest=remaining^bt(u),e=rest&adj[u],p=rest&pairv[u];
 while(opts&&budget>=0){
  int j=__builtin_ctzll(opts);opts&=opts-1;D f=d;
  bool good=true;
  for(M a=e;a;a&=a-1)if(!(f[ix(a)]&=ok[0][j])){good=false;break;}
  if(!good)continue;
  for(M a=p;a;a&=a-1)if(!(f[ix(a)]&=ok[1][j])){good=false;break;}
  if(good&&dfs(f,rest,trans[state][j])){cert[u]=maskv[j];return true;}
 }
 return false;
}
bool solve(const uint16_t *g){
 M ports=0,all=bt(n)-1;for(int i=0;i<n;i++){adj[i]=g[i];if(pc(adj[i])<3)ports|=bt(i);}
 for(int i=0;i<n;i++){
  pairv[i]=(ports&bt(i))?ports&~(bt(i)|adj[i]):0;
  rankv[i]=pc(pairv[i])+5*pc(adj[i]);
 }
 int best=-1,u=0,v=0;
 for(int i=0;i<n;i++)for(M z=adj[i]&(bt(i)-1);z;z&=z-1){
  int j=ix(z),score=rankv[i]+rankv[j];if(score>best){best=score;u=i;v=j;}
 }
 D d;d.fill(ub(56)-1);
 for(int i=0;i<n;i++)for(int a:{u,v}){
  int j=a==u?id[7]:id[56];
  if(adj[a]&bt(i))d[i]&=ok[0][j];
  else if(pairv[a]&bt(i))d[i]&=ok[1][j];
 }
 cert[u]=7;cert[v]=56;
 if(!dfs(d,all^bt(u)^bt(v),0))return false;
 for(int i=0;i<n;i++){if(pc(cert[i])!=3)abort();
  for(int j=0;j<i;j++){
   int s=pc(cert[i]&cert[j]);
   if((adj[i]&bt(j))?s!=0:((ports&bt(i))&&(ports&bt(j))&&(s<1||s>2)))abort();
  }}
 return true;
}
int main(int argc,char**argv){
 init();int slice=atoi(argv[1]);auto start=chrono::steady_clock::now();
 for(n=15;n<=16;n++){
  string tag=to_string(n);
  FILE *in=fopen(("level"+tag+".bin").c_str(),"rb");
  FILE *out=fopen(("eightA"+tag+".bin").c_str(),"ab+");if(!in||!out)return 2;
  fseek(out,0,SEEK_END);long offset=ftell(out);if(offset%16)return 3;
  long done=offset/16;fseek(in,32*done,SEEK_SET);long success=0;uint16_t g[16];
  while(fread(g,32,1,in)==1){
   budget=350;memset(cert,0,sizeof(cert));
   if(solve(g))success++;else memset(cert,0,sizeof(cert));
   if(fwrite(cert,16,1,out)!=1)return 3;
   if(++done%8192==0){
    fflush(out);
    if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>=slice){
     cerr<<"slice end at n="<<n<<", processed prefix="<<done<<endl;return 0;
    }
   }
  }
  if(ferror(in))return 3;
  fclose(in);if(fclose(out))return 3;
  cerr<<"finished n="<<n<<" success in this pass="<<success<<endl;
 }
}
'''
(work/"eightA.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","eightA.cpp","-o","eightA"],
               cwd=work,check=True)
subprocess.run(["./eightA",str(max(1,int(270-time.monotonic()+start)))],cwd=work,check=True)
pop = np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
for n in (15,16):
    f=work/f"eightA{n}.bin"
    if not f.exists() or not f.stat().st_size:
        continue
    a=np.memmap(work/f"level{n}.bin",dtype="=u2",mode="r").reshape(-1,16)
    c=np.memmap(f,dtype="u1",mode="r").reshape(-1,16)
    passed=c[:,0]!=0
    h1=np.zeros(n+1,dtype=np.int64)
    h2=h1.copy()
    for i in range(0,len(c),32768):
        end=min(len(c),i+32768)
        p=np.sum(pop[a[i:end,:n]]<3,axis=1)
        h1+=np.bincount(p[passed[i:end]],minlength=n+1)
        h2+=np.bincount(p[~passed[i:end]],minlength=n+1)
    print(n,"tested",len(c),"of",sizes[n],"certificates",int(passed.sum()),
          "misses",int((~passed).sum()),"by ports (passed,miss):",list(zip(h1.tolist(),h2.tolist())))
    print("Certificate stream SHA256:",hashlib.sha256(c).hexdigest())
print("Elapsed seconds:",round(time.monotonic()-start,1),flush=True)
```
