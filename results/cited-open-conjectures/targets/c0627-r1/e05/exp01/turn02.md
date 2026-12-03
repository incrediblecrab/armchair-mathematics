```python
from pathlib import Path
import tempfile, subprocess
w=Path("/tmp/egz18_h4ytfp45")
base=(w/"a.cpp").read_text().split("int main(){")[0]
src=r'''
#include <chrono>
#include <cstdlib>
struct Search {
 const Bank &bank;
 unsigned supp;
 int n,unit,low,hi,total;
 // Each active capacity is at least low+unit*x with 0<=x<=hi, sum x=total.
 // loss allows a global subtraction from the rectangle lower bounds.
 int loss;
 vector<unsigned> masks;
 int idx[32][32],sz[1024],neg[1024],nr, words;
 vector<unsigned char> dist;
 vector<int> emptyLB;
 long long nodes=0,closed=0,limit;
 int maxdepth=0,stuck=0;
 Search(unsigned s,const Bank &bank,int unit,int low,int hi,int total,int loss):
 bank(bank),supp(s),unit(unit),low(low),hi(hi),total(total),loss(loss){
  n=__builtin_popcount(s); map<unsigned,int> ids;
  auto id=[&](unsigned x){auto it=ids.find(x);if(it!=ids.end())return it->second;
   int t=masks.size();masks.push_back(x);ids[x]=t;return t;};
  for(int i=0;i<32;i++)for(int j=0;j<32;j++){
   unsigned x=0;for(int a=0;a<5;a++)if((i>>a)&1)x|=unsigned(j)<<(5*a);
   idx[i][j]=id(x&s);
  }
  nr=masks.size();
  for(int a=0;a<nr;a++)neg[a]=id(s^masks[a]);
  int K=masks.size();assert(K<=1024); dist.resize(K*K);emptyLB.resize(K);
  for(int a=0;a<K;a++){
   sz[a]=__builtin_popcount(masks[a]);neg[a]=id(s^masks[a]);
   emptyLB[a]=max(0,total-hi*(n-sz[a]));
   for(int b=0;b<K;b++)dist[a*K+b]=hi*__builtin_popcount(masks[a]&~masks[b]);
  }
  words=(bank.m.size()+63)/64;
 }
 // Return a pair minimizing the maximum allowed relaxation, approximately by dyadic search.
 bool pairat(const int *cap,int slack,int &a,int &b){
  int T=bank.T;U bits[64];assert(words<=64);
  for(int h=0;h<(int)bank.m.size();h++){
   auto &v=bank.sums[h];
   bool ok=true;for(int i=1;i<32;i++)if(v[i]>slack+cap[idx[i][31]]){ok=false;break;}if(!ok)continue;
   fill(bits,bits+words,~0ull);
   for(int j=1;j<31;j++){
    int u=T;
    for(int i=1;i<32;i++)u=min(u,T-v[i]+cap[idx[i][j]]+slack);
    if(u<0){ok=false;break;}
    U any=0;auto &k=bank.keep[j][u];for(int t=0;t<words;t++){bits[t]&=k[t];any|=bits[t];}
    if(!any){ok=false;break;}
   }
   if(ok){int t=0;while(!bits[t])t++;a=h;b=64*t+__builtin_ctzll(bits[t]);return true;}
  }return false;
 }
 bool tighten(vector<int>& L,int a,int v){
  if(v<=L[a])return true;
  if(v+L[neg[a]]>total || v>hi*sz[a])return false;
  auto d=&dist[a*masks.size()];
  for(int b=0;b<(int)L.size();b++)L[b]=max(L[b],v-d[b]);
  for(int b=0;b<(int)L.size();b++)if(L[b]+L[neg[b]]>total)return false;
  return true;
 }
 bool dfs(const vector<int>&L,int depth){
  if(++nodes>limit)return false;
  maxdepth=max(maxdepth,depth);
  int cap[1024],a=-1,b=-1;
  for(int t=0;t<nr;t++)cap[t]=max(0,low*sz[t]+unit*L[t]-loss);
  int slack=0;
  while(!pairat(cap,slack,a,b))slack=slack?2*slack:1;
  if(!slack){closed++;return true;}
  int cut=-1,need=0,score=-1000000;
  for(int i=1;i<32;i++)for(int j=1;j<32;j++){
   int s=idx[i][j],req=bank.sums[a][i]+bank.sums[b][j]-bank.T;
   if(req<=cap[s])continue;
   int t=(req+loss-low*sz[s]+unit-1)/unit;
   int top=min(hi*sz[s],total-L[neg[s]]);
   if(t>top)continue;
   int val=100*(req-cap[s])-abs(2*t-1-top-L[s]);
   if(val>score)score=val,cut=s,need=t;
  }
  if(cut<0){stuck++;return false;}
  vector<int> child=L;
  if(tighten(child,neg[cut],total-need+1)&&!dfs(child,depth+1))return false;
  child=L;
  return !tighten(child,cut,need)||dfs(child,depth+1);
 }
};
int main(int argc,char**argv){
 auto oo=orbits(); Bank A(8),B(16);
 int start=argc>1?atoi(argv[1]):0, step=argc>2?atoi(argv[2]):1;
 long long lim=argc>3?atoll(argv[3]):10000;
 int cnt=0,wt=0;long long ns=0;
 auto clock=[](){return chrono::steady_clock::now();};auto begin=clock();
 for(int h=start;h<(int)oo.size();h+=step){
  Search s(oo[h].s,A,2,1,3,33,0);s.limit=lim;
  bool ok=s.dfs(s.emptyLB,0);ns+=s.nodes;
  if(ok){cnt++;wt+=oo[h].n;}
  if(cnt<6||!ok||h%40==0)printf("h=%d S=%x wt=%d ok=%d nodes=%lld leaves=%lld depth=%d stuck=%d\n",h,oo[h].s,oo[h].n,ok,s.nodes,s.closed,s.maxdepth,s.stuck);
  fflush(stdout);
  if(chrono::duration<double>(clock()-begin).count()>65)break;
 }
 printf("done %d certified reps, weight %d nodes %lld\n",cnt,wt,ns);
}
'''
(w/"s.cpp").write_text(base+src)
subprocess.run(["g++","-O3","-std=c++17",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
for start in (0,376,789):
    p=subprocess.run([str(w/"s"),str(start),"31","20000"],stdout=subprocess.PIPE,text=True,timeout=90)
    print(p.stdout[:6000],flush=True)
```
