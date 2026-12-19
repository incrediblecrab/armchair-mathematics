```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

remaining = list(map(int, """75 79 95 111 119 126 127 238 239 247 254 255 269 329 331 333 335 346 351 364 365 366 367 379 380 382 383 397 457 463 492 493 494 495 503 508 510 511 539 543 591 602 603 607 622 623 635 638 639 795 813 827 831 841 843 845 847 858 859 863 875 876 877 878 879 891 892 894 895 937 941 959 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023""".split()))
E = tuple(combinations(range(5), 2))
def reverse(m):
    F = {(i,5) for i in range(5)} | {e for h,e in enumerate(E) if m>>h&1}
    F = {(5-j,5-i) for i,j in F}
    return sum(1<<h for h,e in enumerate(E) if e in F) if all((i,5) in F for i in range(5)) else m
reps = sorted({min(m,reverse(m)) for m in remaining})
assert len(reps)==74

src=r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using B=uint64_t;using V=vector<int>;using C=array<int,5>;using S=bitset<4096>;
struct Move{int r;C c,d;};
int ix(int x){return __builtin_ctz((unsigned)x);}
int wt(int x){return __builtin_popcount((unsigned)x);}
double clocksec(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
V seed(int m){V g(12);auto edge=[&](int a,int b){g[a]|=1<<b;g[b]|=1<<a;};
for(int i=0;i<6;i++)edge(i,i+1);for(int i=0;i<5;i++){edge(i,7+i);edge(6,7+i);}
int h=0;for(int i=7;i<12;i++)for(int j=i+1;j<12;j++)if(m&(1<<h++))edge(i,j);return g;}
vector<pair<C,int>>initial(){vector<pair<C,int>>w{{{0,1,2,3,4},6}};for(int i=0;i<5;i++){
 C c{};int j=0;for(int v=0;v<6;v++)if(v!=i)c[j++]=v;w.emplace_back(c,7+i);}return w;}
V ext(V g,int a){int n=g.size();for(int x=a;x;x&=x-1)g[ix(x)]|=1<<n;g.push_back(a);return g;}
bool path(const V&g){
 array<int,8>p;auto dfs=[&](auto&&self,int k,int allow)->bool{if(k==8)return true;int v=p[k-1];
 for(int t=g[v]&allow;t;t&=t-1){int b=t&-t;p[k]=ix(b);if(self(self,k+1,allow&~(g[v]|b)))return true;}return false;};
 for(int v=0;v<(int)g.size();v++){p[0]=v;if(dfs(dfs,1,((1<<g.size())-1)^(1<<v))){
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)assert(p[i]!=p[j]&&((g[p[i]]>>p[j]&1)==(j==i+1)));return true;}}
 return false;
}
int extract(int x,int s){int q=0,i=0;for(;s;s&=s-1,++i)if(x&(s&-s))q|=1<<i;return q;}
int code(const V&g,int s){int q=0,t=0,k=0;for(;s;s&=s-1){int b=s&-s;q|=extract(g[ix(b)],t)<<(k*(k-1)/2);t|=b;k++;}return q;}
using Tab=array<array<B,2>,64>;
vector<Tab>pairs(32768);bool usedTab[32768];vector<int>sub6;vector<array<S,64>>classes;array<S,12>bit;
void tables(){array<int,8>p;iota(p.begin(),p.end(),0);do{
 if(p[0]>p[7])continue;int q=0;for(int i=1;i<8;i++){int u=min(p[i],p[i-1]),v=max(p[i],p[i-1]);q|=1<<(v*(v-1)/2+u);}
 pairs[q%32768][q>>15&63][q>>27]|=B(1)<<(q>>21&63);usedTab[q%32768]=true;
}while(next_permutation(p.begin(),p.end()));
for(int s=0;s<4096;s++)if(wt(s)==6){sub6.push_back(s);classes.emplace_back();
 for(int a=0;a<4096;a++)classes.back()[extract(a,s)].set(a);}
for(int v=0;v<12;v++)for(int a=0;a<4096;a++)if(a>>v&1)bit[v].set(a);
}
int support(C d){int s=0;for(int v:d)s|=1<<v;return s;}
void checkmove(const V&g,const Move&m){
 int esc=g[m.r]|(1<<m.r);
 for(int j=0;j<5;j++){int c=m.c[j],v=m.d[j];assert(c!=m.r&&!(g[c]&(1<<m.r)));assert(c==v||(g[c]&(1<<v)));esc&=~(g[v]|(1<<v));}
 assert(!esc);
}
struct Dom{Move m;int s;S raw;};
struct Row{S no0,no1,can;};
struct Child{V g,av;Move old{};bool closed=false;map<C,pair<bool,Move>>memo;};
long long childtests,movebranches,ones,pairchecks,apreplay;
struct Scan{
 V g; vector<pair<C,int>>w;S good,live;vector<Dom>ds;V minimal;
 array<int,4096>why,when;map<int,Row> rows;vector<pair<int,int>>blocks;
 map<int,Child>children;set<int>proven,checked;set<pair<int,int>>pq;
 Scan(int m):g(seed(m)),w(initial()){why.fill(-1);when.fill(-1);}
 Row& row(int a){auto [it,fresh]=rows.try_emplace(a);auto&R=it->second;if(!fresh)return R;
 for(auto [j,k]:blocks){auto &q=pairs[k][extract(a,sub6[j])];
 for(int e=0;e<2;e++){S &v=e?R.no1:R.no0;for(B u=q[e];u;u&=u-1)v|=classes[j][__builtin_ctzll(u)];}}
 R.can=~(R.no0&R.no1);R.can.set(a);return R;}
 void prepare(){
 assert(!path(g));for(int a=0;a<4096;a++)if(!path(ext(g,a)))good.set(a);
 live=good;
 for(int j=0;j<(int)sub6.size();j++){int k=code(g,sub6[j]);if(usedTab[k])blocks.emplace_back(j,k);}
 for(auto [c,r]:w){
 set<C>seen;C d;
 auto rec=[&](auto&&self,int j,int esc)->void{
 if(j==5){if(esc)return;C z=d;sort(z.begin(),z.end());if(!seen.insert(z).second)return;
 int s=support(d);S raw=good&bit[r];for(int t=s;t;t&=t-1)raw&=~bit[ix(t)];
 ds.push_back({{r,c,d},s,raw});return;}
 for(int t=g[c[j]]|(1<<c[j]);t;t&=t-1){int v=ix(t);d[j]=v;self(self,j+1,esc&~(g[v]|(1<<v)));}};
 rec(rec,0,g[r]|(1<<r));
 }
 V order(ds.size());iota(order.begin(),order.end(),0);
 stable_sort(order.begin(),order.end(),[&](int i,int j){return ds[i].raw.count()<ds[j].raw.count();});
 for(int i:order){bool keep=true;for(int j:minimal)if((ds[j].raw&~ds[i].raw).none()){keep=false;break;}if(keep)minimal.push_back(i);}
 int clk=0;for(;;){S start=live;
 for(int i:minimal){S members=ds[i].raw&live;assert(members.any());S outstanding=live&~members;
 for(size_t a=members._Find_first();a<4096&&outstanding.any();a=members._Find_next(a))outstanding&=~row(a).can;
 ++clk;for(size_t a=outstanding._Find_first();a<4096;a=outstanding._Find_next(a)){why[a]=i;when[a]=clk;}
 live&=~outstanding;}
 if(live==start)break;}
 }
 void verifydom(int i){
 if(!checked.insert(i).second)return;
 auto&d=ds[i];checkmove(g,d.m);S raw;
 for(int a=0;a<4096;a++)if((a&(1<<d.m.r))&&!(a&d.s)){if(!path(ext(g,a)))raw.set(a);else ++ones;}
 assert(raw==d.raw);
 }
 void reject(int a){
 if(proven.count(a))return;int i=why[a];assert(i>=0);verifydom(i);S v=ds[i].raw;
 for(size_t q=v._Find_first();q<4096;q=v._Find_next(q)){
 int b=q;if(when[b]>=0&&when[b]<when[a]){reject(b);continue;}
 assert(a!=b);if(pq.insert(minmax(a,b)).second){for(int e=0;e<2;e++)assert(path(ext(ext(g,a),b|(e<<12))));++pairchecks;}}
 proven.insert(a);++apreplay;
 }
 // av[s] records precisely the named starting robber vertices with an
 // immediately safe named or admissible fresh reply when cops cover s.
 Child& child(int a){
 auto [it,added]=children.try_emplace(a);Child&h=it->second;if(!added)return h;
 ++childtests;h.g=ext(g,a);h.av.assign(8192,0);auto&R=row(a);
 for(int y=0;y<13;y++){int z=h.g[y]|(1<<y);h.av[8191^z]|=z;}
 for(int e=0;e<2;e++){S valid=live&~(e?R.no1:R.no0);
 for(size_t b=valid._Find_first();b<4096;b=valid._Find_next(b)){int t=b|(e<<12);h.av[8191^t]|=t;}}
 for(int b=1;b<8192;b*=2)for(int start=0;start<8192;start+=2*b)for(int j=start;j<start+b;j++)h.av[j]|=h.av[j+b];
 for(auto [c,r]:w)if(loss(h,c,r,h.old)){h.closed=true;break;}
 return h;
 }
 bool loss(const Child&h,C c,int r,Move&m){
 C d;array<int,6>future{};for(int j=4;j>=0;j--)future[j]=future[j+1]|h.g[c[j]]|(1<<c[j]);
 auto rec=[&](auto&&self,int j,int s)->bool{
 if(h.av[s|future[j]]&(1<<r))return false;
 if(j==5){m={r,c,d};return true;}
 for(int t=h.g[c[j]]|(1<<c[j]);t;t&=t-1){int b=t&-t;d[j]=ix(b);if(self(self,j+1,s|b))return true;}return false;};
 return rec(rec,0,0);
 }
 bool immediate(int a,C c,Move&out){
 Child&h=child(a);if(h.closed){out=h.old;return true;}sort(c.begin(),c.end());
 auto [it,fresh]=h.memo.try_emplace(c);auto&v=it->second;if(fresh)v.first=loss(h,c,12,v.second);
 if(v.first)out=v.second;return v.first;
 }
 void replaychild(int a,const Move&m){
 auto h=ext(g,a);checkmove(h,m);int s=support(m.d);
 for(int t=0;t<8192;t++)if((t&(1<<m.r))&&!(t&s)){
 if(path(ext(h,t)))++ones;
 else {int b=t&4095;assert(good.test(b)&&!live.test(b));reject(b);}}
 }
 bool run(int mask,int &ties,int &minleft){
 prepare();int best=10000;
 for(auto&d:ds)best=min(best,(int)(d.raw&live).count());assert(best>0);
 minleft=best;ties=0;for(auto&d:ds)if((d.raw&live).count()==(size_t)best)++ties;
 for(int i=0;i<(int)ds.size();i++){auto&d=ds[i];S v=d.raw&live;if(v.count()!=(size_t)best)continue;
 vector<pair<int,Move>>leaves;int open=0;
 for(size_t a=v._Find_first();a<4096;a=v._Find_next(a)){Move m;
 if(immediate(a,d.m.d,m))leaves.emplace_back(a,m);else ++open;}
 ++movebranches;minleft=min(minleft,open);
 if(!open){
 verifydom(i);S z=d.raw&~v;for(size_t a=z._Find_first();a<4096;a=z._Find_next(a))reject(a);
 cout<<"closed "<<mask<<" choose r="<<d.m.r<<" C=";for(int x:d.m.c)cout<<x<<'.';
 cout<<" ->";for(int x:d.m.d)cout<<x<<'.';cout<<" leaves";
 for(auto [a,m]:leaves){C dc=d.m.d;sort(dc.begin(),dc.end());
 assert((m.r==12&&m.c==dc)||find(w.begin(),w.end(),make_pair(m.c,m.r))!=w.end());
 replaychild(a,m);cout<<" ["<<a<<":r"<<m.r<<' ';for(int x:m.c)cout<<x<<'.';cout<<"->";for(int x:m.d)cout<<x<<'.';cout<<']';}
 cout<<endl;return true;
 }}
 return false;
 }
};
int main(){
 tables();int m,attempted=0,allties=0;map<int,int>left;double start=clocksec();
 while(cin>>m && clocksec()-start<246){int n=0,s=0;Scan scan(m);bool closed=scan.run(m,n,s);++attempted;allties+=n;if(!closed)++left[s];
 if(attempted%15==0)cout<<"progress "<<attempted<<" seconds "<<clocksec()-start<<endl;}
 cout<<"attempted "<<attempted<<" tied smallest moves "<<allties<<" examined "<<movebranches<<" named witness graphs "<<childtests<<endl;
 cout<<"best number of unresolved child branches in failed masks:";for(auto [k,v]:left)cout<<" "<<k<<":"<<v;cout<<endl;
 cout<<"replay single paths "<<ones<<" pair-path doubles "<<pairchecks<<" ancestor deletions "<<apreplay<<endl;
}
'''
with TemporaryDirectory(prefix="p8-minlook-") as tmp:
    d=Path(tmp); (d/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "g++","-std=c++20","-O3","-march=native",str(d/"scan.cpp"),"-o",str(d/"scan")],check=True)
    p=subprocess.run([str(d/"scan")],input=" ".join(map(str,reps)),text=True,stdout=subprocess.PIPE,timeout=265)
    print(p.stdout,flush=True);p.check_returncode()
    closed={int(s.split()[1]) for s in p.stdout.splitlines() if s.startswith("closed ")}
    new={m for m in remaining if min(m,reverse(m)) in closed}
    print("new closures including reversals",len(new),sorted(new))
    print("still unresolved",len(remaining)-len(new),sorted(set(remaining)-new))
```
