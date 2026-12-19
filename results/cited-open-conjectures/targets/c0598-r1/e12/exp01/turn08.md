```python
import pathlib, shutil, subprocess, tempfile

# A deleted type cannot occur anywhere in a host satisfying the obligations:
# even a non-winning vertex of that type would conflict with a required reply.
# Carry that conclusion into each child, including for types outside the union
# of the move domains. Replay any inherited rejection in its ancestor.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;
using B=uint64_t;using V=vector<int>;using C=array<int,5>;
struct State{C c;int r;};using W=vector<State>;
struct Move{int i,s;C dest;};struct Dom{Move m;V v;};
double tm(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
double stop,finish;string cutoff;int nodes,highest,leaves,jointLeaves;
long long inherited,verified,dual,onePath;
void limit(){if(tm()>stop){cutoff="time";throw 1;}}
int ix(int x){return __builtin_ctz((unsigned)x);}
int wt(int x){return __builtin_popcount((unsigned)x);}
int ex(int x,int s){
#if defined(__BMI2__)
return _pext_u32(x,s);
#else
int a=0,i=0;for(;s;s&=s-1,++i)if(x&(s&-s))a|=1<<i;return a;
#endif
}
int dep(int x,int s){
#if defined(__BMI2__)
return _pdep_u32(x,s);
#else
int a=0;for(;s;s&=s-1,x>>=1)if(x&1)a|=s&-s;return a;
#endif
}
int nxt(int s){int b=s&-s,v=s+b;return v+(((v^s)/b)>>2);}
int code(const V&g,int s){int q=0,t=0,k=0;for(;s;s&=s-1){int b=s&-s;q|=ex(g[ix(b)],t)<<(k*(k-1)/2);t|=b;k++;}return q;}
V seed(int m){V g(12);auto edge=[&](int a,int b){g[a]|=1<<b;g[b]|=1<<a;};
for(int i=0;i<6;i++)edge(i,i+1);for(int i=0;i<5;i++){edge(i,7+i);edge(6,7+i);}
int h=0;for(int i=7;i<12;i++)for(int j=i+1;j<12;j++)if(m&(1<<h++))edge(i,j);return g;}
W initial(){W w{{{0,1,2,3,4},6}};for(int i=0;i<5;i++){C c{};int j=0;for(int v=0;v<6;v++)if(v!=i)c[j++]=v;w.push_back({c,7+i});}return w;}
V ext(V g,int a){int n=g.size();for(int x=a;x;x&=x-1)g[ix(x)]|=1<<n;g.push_back(a);return g;}
map<int,V>singleTab;using Tab=array<array<B,2>,64>;
vector<Tab>pairs(32768);bool usedTab[32768];B low[64][64];
void tables(){array<int,8>p;iota(p.begin(),p.end(),0);do{
 if(p[0]>p[7])continue;int q=0;for(int i=1;i<8;i++){int u=min(p[i],p[i-1]),v=max(p[i],p[i-1]);q|=1<<(v*(v-1)/2+u);}
 singleTab[q%2097152].push_back(q>>21);
 pairs[q%32768][q>>15&63][q>>27]|=B(1)<<(q>>21&63);usedTab[q%32768]=true;
}while(next_permutation(p.begin(),p.end()));for(int s=0;s<64;s++)for(int x=0;x<64;x++)low[s][x&s]|=B(1)<<x;}
bool path(const V&g,array<int,8>&p){
 auto go=[&](auto&&self,int k,int allow)->bool{if(k==8)return true;int v=p[k-1];
 for(int t=g[v]&allow;t;t&=t-1){int b=t&-t;p[k]=ix(b);if(self(self,k+1,allow&~(g[v]|b)))return true;}return false;};
 for(int v=0;v<(int)g.size();v++){p[0]=v;if(go(go,1,((1<<g.size())-1)^(1<<v))){
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)assert(p[i]!=p[j]&&((g[p[i]]>>p[j]&1)==(j==i+1)));return true;}}
 return false;
}
struct Node{
 const V&g;const W&w;Node*P;int n,N,nw,chosen=-1,clk=0;
 vector<B>live;V why,when,A;vector<Dom>ds;
 vector<char>checked,proved;V pcode;vector<array<int,8>>pstore;set<pair<int,int>>checkedPairs;
 Node(const V&g,const W&w,Node*p):g(g),w(w),P(p),n(g.size()),N(1<<n),nw(N/64),live(nw,~B(0)),why(N,-1),when(N,-1){}
 bool has(int a)const{return (live[a>>6]>>(a&63))&1;}
 void initialize(){
 if(P)for(int j=0;j<nw;j++)live[j]=P->live[j%(nw/2)];
 for(int s=127;s<N;s=nxt(s))if(!P||(s&(N>>1))){
 auto it=singleTab.find(code(g,s));if(it==singleTab.end())continue;
 for(int p:it->second){int b=dep(p,s),z=(N-1-s)>>6,base=b>>6;B lo=~low[s&63][b&63];
 for(int t=z;;t=(t-1)&z){live[base|t]&=lo;if(!t)break;}}}
 }
 void domains(){
 vector<Dom> all;
 for(int i=0;i<(int)w.size();i++){limit();auto &c=w[i].c;int r=w[i].r;
 for(int u:c)assert(u!=r&&!(g[u]&(1<<r)));
 vector<char>seen(N),sub(N);vector<Move> moves;C d;
 auto rec=[&](auto&&self,int j,int s,int esc)->void{
 if(j==5){if(!esc&&!seen[s]){seen[s]=1;moves.push_back({i,s,d});}return;}
 int v=c[j];for(int t=g[v]|(1<<v);t;t&=t-1){int b=t&-t,u=ix(b);d[j]=u;self(self,j+1,s|b,esc&~(b|g[u]));}};
 rec(rec,0,0,g[r]|(1<<r));
 for(auto m:moves)for(int t=(m.s-1)&m.s;t;t=(t-1)&m.s)sub[t]=1;
 for(auto m:moves)if(!sub[m.s]){int b=1<<r,z=(N-1)&~(b|m.s);assert(!(b&m.s));V v;
 for(int t=z;;t=(t-1)&z){if(has(t|b))v.push_back(t|b);if(!t)break;}
 if(v.empty()){ds={{m,{}}};return;}all.push_back({m,move(v)});}
 }
 sort(all.begin(),all.end(),[&](const Dom&a,const Dom&b){return make_tuple(a.v.size(),w[a.m.i].r,a.m.s,a.m.i)<make_tuple(b.v.size(),w[b.m.i].r,b.m.s,b.m.i);});
 V mark(N);int stamp=0;for(auto&d:all){++stamp;for(int a:d.v)mark[a]=stamp;bool keep=true;
 for(auto&e:ds){bool sub=true;for(int b:e.v)if(mark[b]!=stamp){sub=false;break;}if(sub){keep=false;break;}}
 if(keep)ds.push_back(move(d));}
 }
 void solve(){
 initialize();domains();if(ds.empty()){cutoff="no forced move";throw 1;}
 if(ds[0].v.empty()){chosen=0;return;}
 vector<pair<int,int>>blocks;for(int s=63;s<N;s=nxt(s)){int q=code(g,s);if(usedTab[q])blocks.push_back({s,q});}
 unordered_map<int,vector<B>>rows;vector<B>scratch(nw),tmp(nw),dset(nw);
 auto row=[&](int a)->const vector<B>&{
 auto it=rows.find(a);if(it!=rows.end())return it->second;limit();
 vector<B>X(nw),Y(nw);
 for(auto [s,key]:blocks){auto &q=pairs[key][ex(a,s)];
 for(int e=0;e<2;e++){auto &v=e?Y:X;for(B u=q[e];u;u&=u-1){
 int b=dep(__builtin_ctzll(u),s),free=(N-1-s)>>6,base=b>>6;B mask=low[s&63][b&63];
 for(int t=free;;t=(t-1)&free){v[base|t]|=mask;if(!t)break;}
 }}}
 for(int j=0;j<nw;j++)X[j]=~(X[j]&Y[j]);X[a>>6]|=B(1)<<(a&63);
 if((rows.size()+1)*nw*8>56*1024*1024){scratch=move(X);return scratch;}
 return rows.emplace(a,move(X)).first->second;
 };
 vector<V> covers(ds.size());vector<char>valid(ds.size());
 for(;;){bool change=false;
 for(int i=0;i<(int)ds.size();i++){
 if((i&31)==0)limit();
 if(valid[i]&&all_of(covers[i].begin(),covers[i].end(),[&](int a){return has(a);}))continue;
 auto&cover=covers[i];cover.clear();valid[i]=1;
 fill(dset.begin(),dset.end(),0);V mem;
 for(int a:ds[i].v)if(has(a)){mem.push_back(a);dset[a>>6]|=B(1)<<(a&63);}
 if(mem.empty()){chosen=i;return;}
 for(int j=0;j<nw;j++)tmp[j]=live[j]&~dset[j];
 stable_sort(mem.begin(),mem.end(),[&](int a,int b){return make_pair(!rows.count(a),wt(a))<make_pair(!rows.count(b),wt(b));});
 for(int a:mem){auto &x=row(a);bool hit=false,rem=false;
 for(int j=0;j<nw;j++){if(tmp[j]&x[j])hit=true;tmp[j]&=~x[j];if(tmp[j])rem=true;}
 if(hit)cover.push_back(a);if(!rem)break;}
 ++clk;
 for(int j=0;j<nw;j++){B z=tmp[j];if(z)change=true;live[j]&=~z;
 while(z){int a=64*j+__builtin_ctzll(z);z&=z-1;why[a]=i;when[a]=clk;}}
 }
 if(!change)break;}
 for(int i=0;i<(int)ds.size();i++){V v;for(int a:ds[i].v)if(has(a))v.push_back(a);
 if(chosen<0||v.size()<A.size()){chosen=i;A=move(v);}}
 sort(A.begin(),A.end());
 }
 bool obstructed(int a){
 if(pcode.empty())pcode.assign(N,-2);
 if(pcode[a]==-2){array<int,8>p;
 if(!path(ext(g,a),p)){pcode[a]=-1;return false;}
 int s=0;for(int v:p)if(v!=n)s|=1<<v;assert(wt(s)==7);
 int id=pstore.size(),z=N-1-s,b=a&s;pstore.push_back(p);++onePath;
 for(int t=z;;t=(t-1)&z){pcode[b|t]=id;if(!t)break;}
 }
 if(pcode[a]<0)return false;
 const auto&p=pstore[pcode[a]];
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
 int v=p[i],u=p[j];int adj=v==n?(a>>u&1):u==n?(a>>v&1):(g[v]>>u&1);assert(adj==(j==i+1));}
 return true;
 }
 void checkdom(int i){
 if(checked.empty())checked.resize(ds.size());
 if(checked[i])return;checked[i]=1;
 auto m=ds[i].m;auto st=w[m.i];int s=0,esc=g[st.r]|(1<<st.r);
 for(int j=0;j<5;j++){int u=m.dest[j],v=st.c[j];assert(v==u||(g[v]&(1<<u)));s|=1<<u;esc&=~(g[u]|(1<<u));}
 assert(s==m.s&&!esc);
 V keep;int b=1<<st.r,z=(N-1)&~(s|b),calls=0;
 for(int t=z;;t=(t-1)&z){int a=b|t;if(!(++calls%256))limit();
 if(!obstructed(a)){
 int v=a&((N>>1)-1);
 if(P&&!P->has(v)){P->reject(v);++inherited;}
 else keep.push_back(a);
 }if(!t)break;}
 assert(keep==ds[i].v);
 }
 void reject(int a){
 assert(!has(a));if(proved.empty())proved.resize(N);if(proved[a])return;
 int i=why[a];
 if(i<0){if(!obstructed(a)){assert(P);P->reject(a&((N>>1)-1));++inherited;}}
 else{checkdom(i);array<int,8>p;
 for(int b:ds[i].v){
 if(when[b]>=0&&when[b]<when[a]){reject(b);continue;}
 assert(b!=a);if(checkedPairs.insert(minmax(a,b)).second){
 auto h=ext(g,a);for(int e=0;e<2;e++)assert(path(ext(h,b|(e<<n)),p));++dual;}
 }}
 proved[a]=1;
 }
 void replay(){
 checkdom(chosen);for(int a:ds[chosen].v)if(!binary_search(A.begin(),A.end(),a))reject(a);++verified;
 }
};
void tree(const V&g,const W&w,Node*p){
 limit();if(++nodes>80){cutoff="nodes";throw 1;}int n=g.size();highest=max(highest,n);
 Node I(g,w,p);I.solve();auto m=I.ds[I.chosen].m;
 if(I.A.empty()){++leaves;if(!I.ds[I.chosen].v.empty())++jointLeaves;}
 else{
 if(n==20){cutoff="order 20";throw 1;}
 C c=m.dest;sort(c.begin(),c.end());W w1=w;w1.push_back({c,n});
 for(int a:I.A)tree(ext(g,a),w1,&I);
 }
 I.replay();
}
int main(){
 tables();auto w=initial();int m,attempted=0;V closed;map<string,int>cuts;
 finish=tm()+250;
 while(cin>>m){
 if(tm()>=finish)break;stop=min(finish,tm()+2.65);nodes=highest=leaves=jointLeaves=0;
 long long old=inherited;++attempted;
 try{
 tree(seed(m),w,nullptr);closed.push_back(m);
 cout<<"closed "<<m<<" nodes/leaves/jointLeaves/order "<<nodes<<'/'<<leaves<<'/'<<jointLeaves<<'/'<<highest<<" ancestor rejection uses "<<inherited-old<<endl;
 }catch(int){++cuts[cutoff];}
 }
 cout<<"attempted "<<attempted<<" closed "<<closed.size()<<" cut";for(auto [k,v]:cuts)cout<<' '<<k<<':'<<v;cout<<endl;
 cout<<"including partial trees: nodes replayed "<<verified<<" inherited rejection uses "<<inherited<<" single path templates "<<onePath<<" double-path pairs "<<dual<<endl;
}
'''
remaining=list(map(int,"""74 75 79 95 111 119 123 126 127 228 238 239 247 254 255 269 319 329 331 333 335 346 351 363 364 365 366 367 375 379 380 382 383 393 397 447 456 457 461 463 492 493 494 495 503 508 510 511 539 543 586 591 602 603 607 622 623 635 638 639 795 813 815 827 831 841 843 845 847 858 859 863 867 875 876 877 878 879 891 892 894 895 937 941 943 959 968 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023""".split()))
from itertools import combinations
E=tuple(combinations(range(5),2))
def reverse(m):
    # The six robbers are indexed by their omitted cop vertex. Label 5 is
    # initially universal among robbers; reversal is admissible iff 0 is too.
    F={(i,5) for i in range(5)}|{e for h,e in enumerate(E) if m>>h&1}
    F={(5-j,5-i) for i,j in F}
    if not all((i,5) in F for i in range(5)):return m
    return sum(1<<h for h,e in enumerate(E) if e in F)
reps=sorted({min(m,reverse(m)) for m in remaining})
assert len(reps)==87 and all(reverse(m) in remaining for m in remaining)
with tempfile.TemporaryDirectory(prefix="inherited-p8-") as tmp:
    d=pathlib.Path(tmp)
    (d/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++20","-O3","-march=native",str(d/"scan.cpp"),"-o",str(d/"scan")],check=True)
    p=subprocess.run([str(d/"scan")],input=" ".join(map(str,reps)),text=True,stdout=subprocess.PIPE,timeout=275)
    print(p.stdout,flush=True)
    p.check_returncode()
    closed={int(s.split()[1]) for s in p.stdout.splitlines() if s.startswith("closed ")}
    new={m for m in remaining if min(m,reverse(m)) in closed}
    print("new closures including reversals",len(new),sorted(new))
    print("unresolved",len(remaining)-len(new),sorted(set(remaining)-new))
```
