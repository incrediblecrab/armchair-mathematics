```python
from pathlib import Path
from itertools import combinations
import shutil, subprocess, tempfile, time

# Reuse a one-witness calculation across destinations: if naming a vertex
# of type t makes (C;named witness) lose, delete (C;t) from the 12-name
# upper bound. This never requires naming two witnesses in the same game.
pending=list(map(int,"63 126 127 175 191 254 255 364 365 366 367 380 382 383 397 399 461 492 493 494 495 508 510 511 607 622 638 639 781 783 840 841 843 845 847 856 858 859 863 876 877 878 879 891 892 894 895 905 909 911 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
pairs=list(combinations(range(5),2))
def orbit(m):
    def E(i,j):return 5 in (i,j) or (m>>pairs.index(tuple(sorted((i,j))))&1)
    if not all(E(0,j) for j in range(1,6)):return (m,)
    h=sum(1<<k for k,(i,j) in enumerate(pairs) if E(5-i,5-j))
    return tuple(sorted({m,h}))

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using B=vector<U>;using G=vector<int>;using C=array<int,5>;
int wt(B const& b){int k=0;for(U x:b)k+=__builtin_popcountll(x);return k;}
int low(int x){return __builtin_ctz(x);}
bool has(B const& b,int i){return b[i>>6]>>(i&63)&1;}
void sb(B& b,int i){b[i>>6]|=U(1)<<(i&63);}
void clr(B& b,int i){b[i>>6]&=~(U(1)<<(i&63));}
template<class F> void each(B const& b,F f){for(int w=0;w<int(b.size());w++){U q=b[w];while(q){int j=__builtin_ctzll(q);q&=q-1;f(64*w+j);}}}
struct H{size_t operator()(B const& b)const{U h=987654321;for(U x:b)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
struct Pool{unordered_map<B,int,H> map;vector<B const*> a;unordered_map<U,int> mem;
 int put(B b){auto p=map.emplace(move(b),int(a.size()));if(p.second)a.push_back(&p.first->first);return p.first->second;}
 int meet(int x,int y){if(x==y)return x;if(x>y)swap(x,y);U k=(U(x)<<32)|unsigned(y);
  auto it=mem.find(k);if(it!=mem.end())return it->second;auto &s=*a[x],&t=*a[y];
  B b(s.size());bool sx=true,sy=true;for(int w=0;w<int(b.size());w++){b[w]=s[w]&t[w];sx&=b[w]==s[w];sy&=b[w]==t[w];}
  int z=sx?x:sy?y:put(move(b));mem.emplace(k,z);return z;}
};
int code(C c){int k=0;for(int v:c)k=16*k+v;return k;}
ostream& operator<<(ostream& o,C c){for(int i=0;i<5;i++)o<<(i?",":"")<<c[i];return o;}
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
 for(int u=0;u<=full;u++){if(__builtin_popcount(u)!=8-extra)continue;int left=u,end=0;bool bad=false;vector<vector<int>> f;
  for(int s=u;s;s&=s-1){int i=low(s),d=__builtin_popcount(a[i]&u);if(d>2){bad=true;break;}if(d<2)end|=1<<i;}if(bad)continue;
  while(left){if(!(left&end)){bad=true;break;}vector<int> p;int x=low(left&end);
   while(true){p.push_back(x);left^=1<<x;if(!(left&a[x]))break;x=low(left&a[x]);}f.push_back(move(p));}
  int l=f.size();if(bad||l>extra+1)continue;set<array<int,3>> seen;vector<int> perm(l);iota(perm.begin(),perm.end(),0);
  do{for(int flip=0;flip<(1<<l);flip++){
   bool dup=false;for(int j=0;j<l;j++)if((flip>>j&1)&&f[perm[j]].size()==1)dup=true;if(dup)continue;
   for(int g=0;g<=l;g++)for(int h=extra==1?l+1:g;h<=l+(extra==1);h++){
    bool ok=true;for(int j=1;j<l;j++)if(j!=g&&j!=h)ok=false;if(!ok)continue;
    array<int,8> p;int len=0;for(int j=0;j<=l;j++){if(j==g)p[len++]=n;if(j==h)p[len++]=n+1;
     if(j<l){auto &v=f[perm[j]];for(int k=0;k<int(v.size());k++)p[len++]=v[(flip>>j&1)?v.size()-1-k:k];}}
    if(len!=8)throw logic_error("path length");int x=0,y=0,z=0;
    for(int k=1;k<8;k++){int i=min(p[k-1],p[k]),j=max(p[k-1],p[k]);if(i==n)z=1;else if(j==n)x|=1<<i;else if(j==n+1)y|=1<<i;}
    if(!seen.insert({x,y,z}).second)continue;
    for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){int v=min(p[i],p[j]),w=max(p[i],p[j]);
     bool E=v==n?z:w==n+1?(y>>v&1):w==n?(x>>v&1):(a[v]>>w&1);if(E!=(j==i+1))throw logic_error("path chord");}
    rs.push_back({u,x,y,z,p});
   }}}while(next_permutation(perm.begin(),perm.end()));
 }return rs;
}
struct Obl{C c;int r;};
vector<Obl> base(){vector<Obl> v={{{0,1,2,3,4},6}};for(int h=0;h<5;h++){C c;int j=0;for(int i=0;i<6;i++)if(i!=h)c[j++]=i;v.push_back({c,7+h});}return v;}
struct Game {
 int n,full,N,W;G a;Layout &L;Pool p;vector<int> id,labels,safe,S;
 vector<B> edge,co;B allowed;vector<vector<int>> nb;vector<Rule> one,two;
 vector<Obl> obs;vector<vector<pair<int,C>>> dest;ofstream& log;int lost=0;
 Game(G A,ofstream& log,Game* root=nullptr,int anchor=-1):
 n(A.size()),full((1<<n)-1),a(A),L(layout(n)),id(1<<n,-1),nb(n),log(log){
  one=rules(a,1);vector<char> bad(full+1);for(auto& r:one){int f=full^r.u;for(int s=f;;s=(s-1)&f){bad[s|r.x]=1;if(!s)break;}}
  for(int v=0;v<n;v++)labels.push_back(v);
  for(int t=0;t<=full;t++)if(!bad[t]){if(root){int i=root->id[t&4095];if(i<0||!has(root->allowed,i))continue;}
    id[t]=labels.size();labels.push_back(n+t);}
  N=labels.size();W=(N+63)/64;allowed.assign(W,~U(0));if(N%64)allowed.back()=(U(1)<<(N%64))-1;
  edge.assign(N,B(W));co=edge;two=rules(a,2);
  unordered_map<int,pair<vector<int>,B>> groups;int last=-1;
  for(auto &r:two){
   if(last!=r.u){groups.clear();last=r.u;}
   for(int h:{r.x,r.y})if(!groups.count(h)){auto &g=groups[h];g.second.assign(W,0);int f=full^r.u;
    for(int s=f;;s=(s-1)&f){int i=id[h|s];if(i>=0){g.first.push_back(i);sb(g.second,i);}if(!s)break;}}
   auto &M=r.z?edge:co;auto &b=groups[r.y].second;for(int i:groups[r.x].first)for(int w=0;w<W;w++)M[i][w]|=b[w];}
  for(int i=n;i<N;i++){for(int w=0;w<W;w++){co[i][w]=allowed[w]&~(co[i][w]&edge[i][w]);edge[i][w]=allowed[w]&~edge[i][w];}
   edge[i][0]=(edge[i][0]&~U(full))|unsigned(labels[i]-n);sb(edge[i],i);sb(co[i],i);}
  for(int i=0;i<n;i++){for(int v=0;v<n;v++)if(v==i||(a[i]>>v&1)){sb(edge[i],v);nb[i].push_back(v);}
   for(int j=n;j<N;j++)if((labels[j]-n)>>i&1)sb(edge[i],j);}
  vector<int> proj(N);if(root){for(int i=0;i<12;i++)proj[i]=i;proj[12]=root->id[anchor];
   for(int i=n;i<N;i++)proj[i]=root->id[(labels[i]-n)&4095];}
  unordered_map<int,int> translated;
  for(auto c:L.rows){B b=allowed;for(int v:c)for(int w=0;w<W;w++)b[w]&=~edge[v][w];int s=p.put(move(b));safe.push_back(s);
   if(root&&c[4]<12){int old=root->S[root->L.idx[code(c)]];auto it=translated.find(old);
    if(it==translated.end()){B b(W);auto &q=*root->p.a[old];for(int i=0;i<N;i++)if(has(q,proj[i]))sb(b,i);
     it=translated.emplace(old,p.put(move(b))).first;}s=p.meet(s,it->second);}S.push_back(s);}
  for(auto o:base())add(o);
 }
 void add(Obl o){obs.push_back(o);vector<pair<int,C>> ds;C mv;vector<char> seen(L.rows.size());
  function<void(int)> f=[&](int j){if(j==5){C D=mv;sort(D.begin(),D.end());int d=L.idx[code(D)];
   if(!seen[d]){seen[d]=1;ds.push_back({d,mv});}return;}for(int v:nb[o.c[j]]){mv[j]=v;f(j+1);}};f(0);dest.push_back(move(ds));}
 void savepaths(string file){ofstream f(file);for(auto const* rs:{&one,&two})for(auto &r:*rs){f<<r.u<<" "<<r.x<<" "<<r.y<<" "<<r.z;
   for(int x:r.p)f<<" "<<x;f<<"\n";}}
 int solve(){unordered_map<int,int> reach;
  while(true){int rounds=0;while(true){vector<int> R;for(int s:S){auto it=reach.find(s);if(it==reach.end()){B b(W);
      each(*p.a[s],[&](int i){for(int w=0;w<W;w++)b[w]|=edge[i][w];});it=reach.emplace(s,p.put(move(b))).first;}R.push_back(it->second);}
    for(auto &ls:L.links){vector<int>T;T.reserve(ls.size());for(auto &l:ls){int z=-1;for(int x:nb[l.v]){int i=R[l.g[x]];z=z<0?i:p.meet(z,i);}T.push_back(z);}R.swap(T);}
    for(int i=0;i<int(S.size());i++)R[i]=p.meet(R[i],S[i]);if(S==R)break;S.swap(R);rounds++;}
   lost=0;for(int h=0;h<int(obs.size());h++)if(!has(*p.a[S[L.idx[code(obs[h].c)]]],obs[h].r))lost|=1<<h;
   log<<"F "<<wt(allowed)-n<<" "<<rounds<<" "<<lost<<"\n";if(lost)return lost;
   vector<array<int,4>> ds;unordered_map<int,int> known;
   for(int h=0;h<int(obs.size());h++){int e=p.put(edge[obs[h].r]);for(auto [d,mv]:dest[h]){
    int s=p.meet(S[d],e);auto &b=*p.a[s];if((b[0]&full)||known.count(s))continue;
    int k=wt(b);if(!k)throw logic_error("domain empty");known[s]=1;ds.push_back({k,h,d,s});}}
   sort(ds.begin(),ds.end());B rem=allowed;
   for(auto t:ds){B sup(W);each(*p.a[t[3]],[&](int i){for(int w=0;w<W;w++)sup[w]|=co[i][w];});
    B del(W);for(int w=0;w<W;w++){del[w]=rem[w]&~sup[w];rem[w]&=sup[w];}
    if(wt(del)){log<<"E "<<t[1]<<" "<<L.rows[t[2]]<<":";each(del,[&](int i){log<<" "<<labels[i]-n;});log<<"\n";}}
   if(rem==allowed)return 0;allowed=move(rem);int al=p.put(allowed);for(int &s:S)s=p.meet(s,al);
  }}
 bool del(int row,int i){if(!has(*p.a[S[row]],i))return false;B b=*p.a[S[row]];clr(b,i);S[row]=p.put(move(b));return true;}
};
int main(int argc,char** argv){
 int m=stoi(argv[1]),budget=stoi(argv[2]);string dir=argv[3],stem=dir+"/"+to_string(m);ofstream log(stem+".trace");
 Game R(seed(m),log);R.savepaths(stem+".paths");map<pair<int,int>,int> prev;int calls=0,updates=0;
 while(!R.solve()&&calls<budget){struct M{int h,d;C mv;vector<int> ts;int repeat;};vector<M> best;int minsz=10000;
  for(int h=0;h<6;h++){int r=R.obs[h].r;for(auto [d,mv]:R.dest[h]){
   if((*R.p.a[R.safe[d]])[0]&R.edge[r][0]&4095)continue;
   B const& f=*R.p.a[R.S[d]];vector<int> ts;int repeat=0;
   for(int i=12;i<R.N;i++)if(has(R.edge[r],i)&&has(f,i)){int t=R.labels[i]-12;ts.push_back(t);repeat+=prev[{d,t}];}
   int k=ts.size();if(k>minsz)continue;if(k<minsz){minsz=k;best.clear();}best.push_back({h,d,mv,ts,repeat});
  }}
  auto cmp=[](M const& a,M const& b){return tie(a.repeat,a.h,a.d,a.mv)<tie(b.repeat,b.h,b.d,b.mv);};
  sort(best.begin(),best.end(),cmp);auto v=best.front();if(v.ts.empty())throw logic_error("unreported loss");
  bool stale=true;for(int t:v.ts)if(!prev[{v.d,t}])stale=false;
  if(stale&&v.repeat>=2*int(v.ts.size()))break;
  log<<"B "<<v.h<<" "<<v.mv<<" D "<<R.L.rows[v.d]<<" :";for(int t:v.ts)log<<" "<<t;log<<"\n";
  bool all=true;int changed=0;vector<string> report;
  for(int t:v.ts){
   int id=R.id[t];log<<"A "<<t<<"\n";Game g(ext(seed(m),t),log,&R,t);calls++;prev[{v.d,t}]++;
   string pf=stem+"-"+to_string(t)+".paths";if(!ifstream(pf))g.savepaths(pf);
   bool global=g.solve()!=0;int gone=0;bool focal=true;
   // These transfers use SIX obligations only, never the seventh obligation.
   for(int row=0;row<int(R.S.size());row++){
    int j=g.L.idx[code(R.L.rows[row])];
    if((global||!has(*g.p.a[g.S[j]],12))&&R.del(row,id))gone++;}
   if(global)clr(R.allowed,id);
   else if(has(*R.p.a[R.S[v.d]],id)){
    g.add({R.L.rows[v.d],12});log<<"pointed\n";focal=g.solve()!=0;
    if(focal)gone+=R.del(v.d,id);
   }
   report.push_back(to_string(t)+":"+to_string(global?2:focal?1:0)+":"+to_string(gone));
   log<<"transfer "<<t<<" "<<global<<" "<<focal<<" "<<gone<<"\n";changed+=gone;all&=focal;
  }
  updates+=changed;
  if(all){cout<<"CLOSED "<<m<<" tests "<<calls<<" transfers "<<updates<<" from "<<R.obs[v.h].c<<";"<<R.obs[v.h].r<<" via "<<v.mv<<" branches";
   for(auto s:report)cout<<" "<<s;cout<<"\n";return 0;}
  if(!changed&&stale)break;
 }
 cout<<(R.lost?"INDIRECT ":"OPEN ")<<m<<" tests "<<calls<<" transfers "<<updates<<" root-loss "<<R.lost<<"\n";
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix="p8-transfer-") as directory:
    wd=Path(directory);(wd/"solver.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(wd/"solver.cpp"),"-o",str(wd/"solver")],check=True)
    order=sorted({min(orbit(m)) for m in pending},key=lambda m:(-len(orbit(m)),m))
    won=[];open_=[];nt=0
    for m in order:
        if time.monotonic()-start>242:break
        text=subprocess.check_output([str(wd/"solver"),str(m),"10",str(wd)],text=True).strip()
        outcome=text.split()[0];nt+=int(text.split()[3])
        if outcome!="OPEN":
            won.extend(orbit(m));print(text,flush=True)
            if len(won)<=3:
                rows=(wd/f"{m}.trace").read_text().splitlines()
                print("Witness-transfer replay",m,[s for s in rows if s.startswith(("B ","transfer ","F "))],flush=True)
        else:open_.extend(orbit(m))
        if (len(won)+len(open_))%12<len(orbit(m)):print("progress",m,len(won),len(open_),round(time.monotonic()-start,1),flush=True)
    print("New excluded labels",sorted(won),"\nUnresolved tested",sorted(open_),
          "\nUntested representatives",[m for m in order if m not in won and m not in open_],
          "\nOne-witness solves",nt,"elapsed",round(time.monotonic()-start,1),flush=True)
```
