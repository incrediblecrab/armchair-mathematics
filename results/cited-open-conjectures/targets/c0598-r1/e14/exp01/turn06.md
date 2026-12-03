```python
from pathlib import Path
import tempfile, subprocess, shutil, time, json
from itertools import combinations

live = list(map(int, "47 63 119 126 127 175 191 247 254 255 269 271 364 365 366 367 380 382 383 397 399 461 492 493 494 495 508 510 511 607 622 635 638 639 779 781 783 813 840 841 843 845 847 856 858 859 863 873 876 877 878 879 891 892 894 895 905 909 911 937 941 968 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
work = Path(tempfile.mkdtemp(prefix="p8-min-domain-"))
start = time.monotonic()
# First solve the 12-name game. Among moves without an immediately safe
# named reply, minimize the number of types still viable AT THAT DESTINATION.
# For each surviving type solve the 13-name game. No second witness is named.
source=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using B=vector<U>;using G=vector<int>;using C=array<int,5>;
int pc(int m){return __builtin_popcount(m);}
int low(int m){return __builtin_ctz(m);}
int wt(B const& b){int k=0;for(U x:b)k+=__builtin_popcountll(x);return k;}
bool has(B const& b,int i){return b[i/64]>>(i%64)&1;}
void sb(B& b,int i){b[i/64]|=U(1)<<(i%64);}
template<class F> void each(B const& b,F f){for(int w=0;w<int(b.size());w++){U q=b[w];while(q){int j=__builtin_ctzll(q);q&=q-1;f(64*w+j);}}}
struct Hash{size_t operator()(B const& b)const{U h=987654321;for(U x:b)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
struct Pool{unordered_map<B,int,Hash> table;vector<B const*> a;unordered_map<U,int> mem;
 int put(B b){auto p=table.emplace(move(b),int(a.size()));if(p.second)a.push_back(&p.first->first);return p.first->second;}
 int meet(int x,int y){if(x==y)return x;if(x>y)swap(x,y);U k=(U(x)<<32)|unsigned(y);
  auto it=mem.find(k);if(it!=mem.end())return it->second;auto &s=*a[x],&t=*a[y];
  B b(s.size());bool sx=true,sy=true;for(int w=0;w<int(b.size());w++){b[w]=s[w]&t[w];sx&=b[w]==s[w];sy&=b[w]==t[w];}
  int z=sx?x:sy?y:put(move(b));mem.emplace(k,z);return z;}
};
int code(C c){int k=0;for(int v:c)k=16*k+v;return k;}
struct Link{int v,g[13];};
struct Layout{vector<C> rows;vector<int> idx;array<vector<Link>,5> links;
 Layout(int n):idx(1<<20,-1){array<vector<vector<int>>,6> F;F[0].push_back({});
  for(int j=1;j<=5;j++)for(auto const& d:F[j-1])for(int x=d.empty()?0:d.back();x<n;x++){auto q=d;q.push_back(x);F[j].push_back(move(q));}
  for(auto &d:F[5]){C c;copy(d.begin(),d.end(),c.begin());idx[code(c)]=rows.size();rows.push_back(c);}
  auto prev=idx;for(int j=4;j>=0;j--){vector<int> next(1<<20,-1);
   for(auto &d:F[j])for(auto &s:F[5-j]){C c;copy(d.begin(),d.end(),c.begin());copy(s.begin(),s.end(),c.begin()+j);
    Link L;L.v=s[0];next[code(c)]=links[4-j].size();
    for(int x=0;x<n;x++){C b=c;b[j]=x;sort(b.begin(),b.begin()+j+1);L.g[x]=prev[code(b)];}
    links[4-j].push_back(L);}prev.swap(next);}
 }};
Layout& layout(int n){static Layout a(12),b(13);return n==12?a:b;}
G seed(int m){G a(12);auto edge=[&](int i,int j){a[i]|=1<<j;a[j]|=1<<i;};
 for(int i=0;i<6;i++)edge(i,i+1);for(int i=0;i<5;i++){edge(i,i+7);edge(6,i+7);}
 int k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,k++)if(m>>k&1)edge(i+7,j+7);return a;}
G ext(G a,int t){int n=a.size();for(int i=0;i<n;i++)if(t>>i&1)a[i]|=1<<n;a.push_back(t);return a;}
struct Rule{int u,x,y,z;array<int,8> p;};
vector<Rule> rules(G const& a,int extra){
 int n=a.size(),full=(1<<n)-1;vector<Rule> rs;
 for(int u=0;u<=full;u++){if(pc(u)!=8-extra)continue;
  vector<vector<int>> f;int left=u,end=0;bool bad=false;
  for(int s=u;s;s&=s-1){int i=low(s),d=pc(a[i]&u);if(d>2){bad=true;break;}if(d<2)end|=1<<i;}
  if(bad)continue;
  while(left){if(!(left&end)){bad=true;break;}vector<int> p;int x=low(left&end);
   while(true){p.push_back(x);left^=1<<x;if(!(left&a[x]))break;x=low(left&a[x]);}f.push_back(move(p));}
  int l=f.size();if(bad||l>extra+1)continue;
  set<array<int,3>> seen;vector<int> perm(l);iota(perm.begin(),perm.end(),0);
  do{for(int flip=0;flip<(1<<l);flip++){
   bool dup=false;for(int j=0;j<l;j++)if((flip>>j&1)&&f[perm[j]].size()==1)dup=true;if(dup)continue;
   for(int g=0;g<=l;g++)for(int h=extra==1?l+1:g;h<=l+(extra==1);h++){
    bool ok=true;for(int j=1;j<l;j++)if(j!=g&&j!=h)ok=false;if(!ok)continue;
    array<int,8> p;int len=0;for(int j=0;j<=l;j++){
     if(j==g)p[len++]=n;if(j==h)p[len++]=n+1;
     if(j<l){auto &v=f[perm[j]];for(int k=0;k<int(v.size());k++)p[len++]=v[(flip>>j&1)?v.size()-1-k:k];}}
    if(len!=8)throw logic_error("order");int x=0,y=0,z=0;
    for(int k=1;k<8;k++){int i=min(p[k-1],p[k]),j=max(p[k-1],p[k]);
     if(i==n)z=1;else if(j==n)x|=1<<i;else if(j==n+1)y|=1<<i;}
    if(!seen.insert({x,y,z}).second)continue;
    for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
     int v=min(p[i],p[j]),w=max(p[i],p[j]);bool E=v==n?z:w==n+1?(y>>v&1):w==n?(x>>v&1):(a[v]>>w&1);
     if(E!=(j==i+1))throw logic_error("invalid path certificate");}
    rs.push_back({u,x,y,z,p});
   }} }while(next_permutation(perm.begin(),perm.end()));
 }return rs;
}
struct Obl{C c;int r;};
vector<Obl> baseobs(){vector<Obl> v;for(int h=5;h>=0;h--){C c;int j=0;for(int i=0;i<6;i++)if(i!=h)c[j++]=i;v.push_back({c,h==5?6:7+h});}
 reverse(v.begin()+1,v.end());return v;}
string cops(C c){ostringstream s;for(int i=0;i<5;i++)s<<(i?",":"")<<c[i];return s.str();}
struct Game{
 int n,full,N,W;G a;Layout &L;Pool p;vector<int> id,labels,ts,safe,S;
 vector<B> edge,co;B allowed;vector<vector<int>> nb;vector<Rule> one,two;
 vector<int> firstbad;vector<Obl> obs;vector<vector<pair<int,C>>> targets;
 ostringstream trace;int lost=0;long long finalstates=0;int strict=0;
 Game(G A,vector<Obl> Q,Game* root=nullptr,int anchor=-1):
 n(A.size()),full((1<<n)-1),a(A),L(layout(n)),id(1<<n,-1),nb(n),firstbad(1<<n,-1),obs(Q){
  one=rules(a,1);for(int j=0;j<int(one.size());j++){auto& r=one[j];int f=full^r.u;
   for(int s=f;;s=(s-1)&f){firstbad[s|r.x]=j;if(!s)break;}}
  for(int v=0;v<n;v++)labels.push_back(v);
  for(int t=0;t<=full;t++)if(firstbad[t]<0){
   if(root){int i=root->id[t&4095];if(i<0||!has(root->allowed,i))continue;}
   id[t]=labels.size();labels.push_back(n+t);ts.push_back(t);}
  N=labels.size();W=(N+63)/64;allowed.assign(W,~U(0));if(N%64)allowed.back()=(U(1)<<(N%64))-1;
  edge.assign(N,B(W));co=edge;two=rules(a,2);
  unordered_map<int,pair<vector<int>,B>> groups;int last=-1;
  for(auto &r:two){
   if(last!=r.u){groups.clear();last=r.u;}
   for(int h:{r.x,r.y})if(!groups.count(h)){auto &g=groups[h];g.second.assign(W,0);int f=full^r.u;
    for(int s=f;;s=(s-1)&f){int i=id[h|s];if(i>=0){g.first.push_back(i);sb(g.second,i);}if(!s)break;}}
   auto &M=r.z?edge:co;auto &b=groups[r.y].second;for(int i:groups[r.x].first)for(int w=0;w<W;w++)M[i][w]|=b[w];}
  for(int i=n;i<N;i++){for(int w=0;w<W;w++){
    co[i][w]=allowed[w]&~(co[i][w]&edge[i][w]);edge[i][w]=allowed[w]&~edge[i][w];}
   edge[i][0]=(edge[i][0]&~U(full))|unsigned(labels[i]-n);sb(edge[i],i);sb(co[i],i);}
  for(int i=0;i<n;i++){for(int v=0;v<n;v++)if(v==i||(a[i]>>v&1)){sb(edge[i],v);nb[i].push_back(v);}
   for(int j=n;j<N;j++)if((labels[j]-n)>>i&1)sb(edge[i],j);}
  vector<int> proj(N);if(root){for(int i=0;i<12;i++)proj[i]=i;proj[12]=root->id[anchor];
   for(int i=n;i<N;i++)proj[i]=root->id[(labels[i]-n)&4095];}
  unordered_map<int,int> translated;
  for(auto c:L.rows){B b=allowed;for(int v:c)for(int w=0;w<W;w++)b[w]&=~edge[v][w];
   int s=p.put(move(b));safe.push_back(s);
   if(root && c[4]<12){int old=root->S[root->L.idx[code(c)]];auto it=translated.find(old);
    if(it==translated.end()){B b(W);auto &q=*root->p.a[old];for(int i=0;i<N;i++)if(has(q,proj[i]))sb(b,i);
     it=translated.emplace(old,p.put(move(b))).first;}s=p.meet(s,it->second);}
   S.push_back(s);}
  for(auto o:obs){vector<pair<int,C>> ds;C mv;vector<char> seen(L.rows.size());
   function<void(int)> f=[&](int j){if(j==5){C D=mv;sort(D.begin(),D.end());int d=L.idx[code(D)];
     if(!seen[d]){seen[d]=1;ds.push_back({d,mv});}return;}
    for(int v:nb[o.c[j]]){mv[j]=v;f(j+1);}};f(0);targets.push_back(move(ds));}
 }
 int solve(){
  unordered_map<int,int> reach;
  int phase=0;while(true){
   vector<vector<int>> hist,RR;
   while(true){vector<int> R;for(int s:S){auto it=reach.find(s);if(it==reach.end()){B b(W);
      each(*p.a[s],[&](int i){for(int w=0;w<W;w++)b[w]|=edge[i][w];});it=reach.emplace(s,p.put(move(b))).first;}R.push_back(it->second);}
    hist.push_back(S);RR.push_back(R);
    for(auto &ls:L.links){vector<int>T;T.reserve(ls.size());for(auto &l:ls){int z=-1;for(int x:nb[l.v]){int i=R[l.g[x]];z=z<0?i:p.meet(z,i);}T.push_back(z);}R.swap(T);}
    for(int i=0;i<int(S.size());i++)R[i]=p.meet(R[i],S[i]);if(S==R)break;S.swap(R);strict++;}
   lost=0;finalstates=0;for(int s:S)finalstates+=wt(*p.a[s]);
   for(int h=0;h<int(obs.size());h++)if(!has(*p.a[S[L.idx[code(obs[h].c)]]],obs[h].r))lost|=1<<h;
   trace<<"F "<<phase<<" "<<wt(allowed)-n<<" "<<hist.size()-1<<" "<<finalstates<<" "<<lost<<"\n";
   if(lost){int h=low(lost),row=L.idx[code(obs[h].c)],r=obs[h].r,j=0;
    while(has(*p.a[hist[j][row]],r))j++;
    trace<<"L "<<h<<" "<<j;if(j){bool found=false;for(auto [d,mv]:targets[h])if(!has(*p.a[RR[j-1][d]],r)){
     trace<<" "<<cops(mv);found=true;break;}if(!found)throw logic_error("missing move");}trace<<"\n";return lost;}
   vector<array<int,4>> ds;unordered_map<int,int> known;
   for(int h=0;h<int(obs.size());h++){int e=p.put(edge[obs[h].r]);for(auto [d,mv]:targets[h]){
     int s=p.meet(S[d],e);auto &b=*p.a[s];if((b[0]&full)||known.count(s))continue;
     int k=wt(b);if(!k)throw logic_error("empty domain");known[s]=1;ds.push_back({k,h,d,s});}}
   sort(ds.begin(),ds.end());B rem=allowed;
   for(auto t:ds){B sup(W);each(*p.a[t[3]],[&](int i){for(int w=0;w<W;w++)sup[w]|=co[i][w];});
    B del(W);for(int w=0;w<W;w++){del[w]=rem[w]&~sup[w];rem[w]&=sup[w];}
    if(wt(del)){trace<<"E "<<t[1]<<" "<<cops(L.rows[t[2]])<<":";each(del,[&](int i){trace<<" "<<labels[i]-n;});trace<<"\n";}}
   if(rem==allowed)return 0;allowed=move(rem);int al=p.put(allowed);for(int &s:S)s=p.meet(s,al);phase++;
  }
 }
 void savepaths(ostream& o){
  for(auto const* rs:{&one,&two})for(auto &r:*rs){o<<"P "<<r.u<<" "<<r.x<<" "<<r.y<<" "<<r.z;
   for(int x:r.p)o<<" "<<x;o<<"\n";}
 }
};
int main(int argc,char** argv){
 int m=stoi(argv[1]),budget=stoi(argv[2]);string dir=argv[3];auto q=baseobs();Game root(seed(m),q);
 if(root.solve()){cout<<"ROOT-LOSS "<<m<<" "<<root.lost<<"\n";ofstream f(dir+"/root-"+to_string(m));f<<root.trace.str();root.savepaths(f);return 0;}
 struct Move{int cnt,raw,h,d;C mv;vector<int> types;};vector<Move> moves;
 for(int h=0;h<6;h++){int r=q[h].r;for(auto [d,mv]:root.targets[h]){
   auto const& s=*root.p.a[root.safe[d]];if(s[0]&root.edge[r][0]&4095)continue;
   B const& f=*root.p.a[root.S[d]];vector<int> ts;int raw=0;for(int i=12;i<root.N;i++)if(has(root.edge[r],i)){
    raw+=has(s,i);if(has(f,i))ts.push_back(root.labels[i]-12);}
   moves.push_back({int(ts.size()),raw,h,d,mv,ts});
 }}
 sort(moves.begin(),moves.end(),[&](Move const& a,Move const& b){
  return make_tuple(a.cnt,a.raw,q[a.h].r,a.d,a.mv)<make_tuple(b.cnt,b.raw,q[b.h].r,b.d,b.mv);});
 int best=moves.front().cnt;if(best<=0)throw logic_error("unreported root loss");
 // Identical destination and witness give the same branch even if arrived
 // at by a different legal labelled move.
 set<pair<int,int>> wins,losses;set<vector<pair<int,int>>> seen;
 int choices=0,tests=0;bool closed=false;ostringstream log;
 for(auto &v:moves){if(v.cnt!=best||choices>=budget)break;
  vector<pair<int,int>> signature;for(int t:v.types)signature.push_back({v.d,t});
  if(!seen.insert(signature).second)continue;choices++;
  bool all=true;ostringstream summary;
  for(int t:v.types){auto key=make_pair(v.d,t);
   if(!wins.count(key)&&!losses.count(key)){auto obs=q;obs.push_back({root.L.rows[v.d],12});
    Game g(ext(seed(m),t),obs,&root,t);int lost=g.solve();tests++;
    (lost?losses:wins).insert(key);summary<<" "<<t<<":"<<lost<<":"<<g.finalstates;
    if(lost){ofstream f(dir+"/"+to_string(m)+"-"+to_string(v.d)+"-"+to_string(t));f<<g.trace.str();g.savepaths(f);}
   }else summary<<" "<<t<<(wins.count(key)?":W":":L");
   all &= losses.count(key)>0;
  }
  log<<";"<<v.h<<"/"<<cops(v.mv)<<"/"<<v.raw<<"["<<summary.str()<<"]";
  if(all){closed=true;break;}
 }
 cout<<(closed?"CLOSED ":"OPEN ")<<m<<" "<<best<<" "<<choices<<" "<<tests<<" "<<wins.size()<<" "<<losses.size()<<" "<<log.str()<<"\n";
 if(closed){ofstream f(dir+"/root-"+to_string(m));f<<root.trace.str();root.savepaths(f);}
}
'''
(work/"x.cpp").write_text(source)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(work/"x.cpp"),"-o",str(work/"x")],check=True)
pairs=list(combinations(range(5),2))
def orbit(m):
    def E(i,j):return 5 in (i,j) or (m>>pairs.index(tuple(sorted((i,j))))&1)
    if not all(E(0,j) for j in range(1,6)):return (m,)
    h=sum(1<<k for k,(i,j) in enumerate(pairs) if E(5-i,5-j))
    return tuple(sorted({m,h}))
order=sorted({min(orbit(m)) for m in live},key=lambda m:(-len(orbit(m)),m))
closed=[];surv=[];bs=[0,0];tested=[]
for m in order:
    if time.monotonic()-start>247:break
    z=subprocess.check_output([str(work/"x"),str(m),"3",str(work)],text=True).strip()
    ok=not z.startswith("OPEN");(closed if ok else surv).extend(orbit(m));tested.append(m)
    if not z.startswith("ROOT-LOSS"):
        a=z.split(maxsplit=7);bs[0]+=int(a[5]);bs[1]+=int(a[6])
    if ok or len(tested)<=3 or m in (571,1023):print(z,flush=True)
    if len(tested)%16==0:print("progress",len(tested),round(time.monotonic()-start,1),flush=True)
print("Closed labels",sorted(closed),"\nSurvived tested minimum choices",sorted(surv),
      "\nUntested reps",order[len(tested):],"\nDistinct branch tests per seed summed: surviving/lost",bs,
      "\nElapsed",round(time.monotonic()-start,1),flush=True)
```
