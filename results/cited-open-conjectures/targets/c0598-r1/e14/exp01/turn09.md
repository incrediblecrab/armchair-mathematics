```python
from pathlib import Path
from itertools import combinations
import shutil, subprocess, tempfile, time

# If a required winning position has just one abstract reply to a legal move,
# the resulting position is itself required. Propagate this implication without
# naming a second vertex. For a singleton unnamed type, only existence of SOME
# winning vertex of that type is inferred.
pending = list(map(int, "63 126 127 175 191 254 255 364 365 366 367 380 382 383 397 399 461 492 493 494 495 508 510 511 607 622 638 639 781 783 841 843 845 847 856 858 859 863 876 877 878 879 891 892 894 895 905 909 911 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
pairs = list(combinations(range(5), 2))
def orbit(m):
    def E(i,j): return 5 in (i,j) or (m >> pairs.index(tuple(sorted((i,j)))) & 1)
    if not all(E(0,j) for j in range(1,6)): return (m,)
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
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;using B=vector<U>;using G=vector<int>;using C=array<int,5>;
int wt(B const& b){int k=0;for(U x:b)k+=__builtin_popcountll(x);return k;}
int low(int x){return __builtin_ctz(x);}
bool has(B const& b,int i){return (b[i>>6]>>(i&63))&1;}
void sb(B& b,int i){b[i>>6]|=U(1)<<(i&63);}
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
Layout& lay(int n){static Layout a(12),b(13);return n==12?a:b;}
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
using State=pair<int,int>;
struct Game{
 int n,full,N,W;G a;Layout &L;Pool p;vector<int> id,labels,safe,S;
 vector<B> edge,co;B allowed;vector<vector<int>> nb;vector<vector<short>> D;
 vector<State> req;ofstream& log;int lost=0,ph=0,maxq=0;long long finalstates=0;
 Game(G A,ofstream& log,string path,Game* root=nullptr,int anchor=-1):
 n(A.size()),full((1<<n)-1),a(A),L(lay(n)),id(1<<n,-1),nb(n),D(L.rows.size()),log(log){
  auto one=rules(a,1),two=rules(a,2);ofstream paths(path);
  for(auto const* rs:{&one,&two})for(auto &r:*rs){paths<<r.u<<" "<<r.x<<" "<<r.y<<" "<<r.z;for(int x:r.p)paths<<" "<<x;paths<<"\n";}
  vector<char> bad(full+1);for(auto& r:one){int f=full^r.u;for(int s=f;;s=(s-1)&f){bad[s|r.x]=1;if(!s)break;}}
  for(int v=0;v<n;v++)labels.push_back(v);
  for(int t=0;t<=full;t++)if(!bad[t]){if(root){int i=root->id[t&4095];if(i<0||!has(root->allowed,i))continue;}
    id[t]=labels.size();labels.push_back(n+t);}
  N=labels.size();W=(N+63)/64;allowed.assign(W,~U(0));if(N%64)allowed.back()=(U(1)<<(N%64))-1;
  edge.assign(N,B(W));co=edge;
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
  req.push_back({L.idx[code({0,1,2,3,4})],6});
  for(int h=0;h<5;h++){C c;int j=0;for(int i=0;i<6;i++)if(i!=h)c[j++]=i;req.push_back({L.idx[code(c)],7+h});}
 }
 vector<short> const& moves(int row){
  if(!D[row].empty())return D[row];C mv,src=L.rows[row];vector<char> seen(L.rows.size());
  function<void(int)> f=[&](int j){if(j==5){C g=mv;sort(g.begin(),g.end());int d=L.idx[code(g)];if(!seen[d]){seen[d]=1;D[row].push_back(d);}return;}
    for(int x:nb[src[j]]){mv[j]=x;f(j+1);}};f(0);sort(D[row].begin(),D[row].end());return D[row];
 }
 C labelled(int c,int d){C s=L.rows[c],g=L.rows[d];do{bool ok=true;for(int j=0;j<5;j++)if(s[j]!=g[j]&&!(a[s[j]]>>g[j]&1)){ok=false;break;}if(ok)return g;}while(next_permutation(g.begin(),g.end()));throw logic_error("illegal move");}
 int solve(){
  unordered_map<int,int> reach;
  while(true){vector<vector<int>> hist,RR;
   while(true){vector<int> R;for(int s:S){auto it=reach.find(s);if(it==reach.end()){B b(W);
      each(*p.a[s],[&](int i){for(int w=0;w<W;w++)b[w]|=edge[i][w];});it=reach.emplace(s,p.put(move(b))).first;}R.push_back(it->second);}
    hist.push_back(S);RR.push_back(R);
    for(auto &ls:L.links){vector<int>T;T.reserve(ls.size());for(auto &l:ls){int z=-1;for(int x:nb[l.v]){int i=R[l.g[x]];z=z<0?i:p.meet(z,i);}T.push_back(z);}R.swap(T);}
    for(int i=0;i<int(S.size());i++)R[i]=p.meet(R[i],S[i]);if(S==R)break;S.swap(R);}
   ph++;lost=0;finalstates=0;for(int s:S)finalstates+=wt(*p.a[s]);for(int h=0;h<int(req.size());h++)if(!has(*p.a[S[req[h].first]],req[h].second))lost|=1<<h;
   log<<"F "<<wt(allowed)-n<<" "<<hist.size()-1<<" "<<finalstates<<" "<<lost<<"\n";
   if(lost){auto [c,r]=req[low(lost)];int j=0;while(has(*p.a[hist[j][c]],r))j++;
    log<<"L "<<L.rows[c]<<" "<<r<<" "<<j;if(j){bool found=false;for(int d:moves(c))if(!has(*p.a[RR[j-1][d]],r)){log<<" "<<labelled(c,d);found=true;break;}if(!found)throw logic_error("no eliminating move");}log<<"\n";return lost;}
   vector<State> q=req;set<State> seen(q.begin(),q.end());unordered_set<U> visited;
   unordered_set<int> applied;B keep=allowed;
   auto impose=[&](B const& support,int qi,int d){B del(W);for(int w=0;w<W;w++){del[w]=keep[w]&~support[w];keep[w]&=support[w];}
     if(wt(del)){log<<"E "<<qi<<" "<<d<<" :";each(del,[&](int i){if(i<n)throw logic_error("excluded named");log<<" "<<labels[i]-n;});log<<"\n";}};
   // The caps omit implications, never replies in the game fixed point.
   const int cap=180;
   for(int qi=0;qi<int(q.size());qi++){
    auto [c,r]=q[qi];if(r>=n)impose(co[r],qi,-1);
    for(int d:moves(c)){
     U k=(U(r)<<32)|unsigned(d);if(!visited.insert(k).second)continue;
     auto &s=*p.a[S[d]],&e=edge[r];U named=s[0]&e[0]&full;
     if(__builtin_popcountll(named)>=2)continue;
     array<int,16> x;int count=0;bool many=false;
     for(int w=0;w<W&&!many;w++){U v=s[w]&e[w];if(named&&((w?v:v&~U(full)))){many=true;break;}
      while(v){if(count==16){many=true;break;}x[count++]=64*w+__builtin_ctzll(v);v&=v-1;}}
     if(many)continue;if(!count)throw logic_error("empty required reply domain");
     if(count==1&&q.size()<cap&&seen.insert({d,x[0]}).second){log<<"Q "<<q.size()<<" "<<qi<<" "<<L.rows[d]<<" "<<labels[x[0]]<<"\n";q.push_back({d,x[0]});}
     if(!named){B b(W);for(int j=0;j<count;j++)sb(b,x[j]);int key=p.put(move(b));if(applied.insert(key).second){
       B sup(W);for(int i=0;i<count;i++)for(int w=0;w<W;w++)sup[w]|=co[x[i]][w];impose(sup,qi,d);}}
    }
   }
   maxq=max(maxq,int(q.size()));if(keep==allowed)return 0;allowed=move(keep);int al=p.put(allowed);for(int &s:S)s=p.meet(s,al);
  }
 }
};
int main(int argc,char** argv){
 int m=stoi(argv[1]);string stem=string(argv[2])+"/"+to_string(m);ofstream log(stem+".trace");
 Game R(seed(m),log,stem+".paths");if(R.solve()){cout<<"ROOT "<<m<<" bits "<<R.lost<<" phases "<<R.ph<<" maxQ "<<R.maxq<<"\n";return 0;}
 using Key=tuple<int,int,int,int>;Key best{100000,100000,0,0};int bh=-1,bd=-1;vector<int> bt;
 for(int h=0;h<6;h++){auto [c,r]=R.req[h];for(int d:R.moves(c)){
   auto &e=R.edge[r],&s=*R.p.a[R.safe[d]],&f=*R.p.a[R.S[d]];
   if(s[0]&e[0]&4095)continue;int raw=0;vector<int> ts;
   for(int i=12;i<R.N;i++)if(has(e,i)){raw+=has(s,i);if(has(f,i))ts.push_back(R.labels[i]-12);}
   Key k{int(ts.size()),raw,r,d};if(k<best){best=k;bh=h;bd=d;bt=move(ts);}
 }}
 if(bt.empty())throw logic_error("no branch");auto [c,r]=R.req[bh];
 cout<<"MASK "<<m<<" root "<<R.L.rows[c]<<";"<<r<<" move "<<R.labelled(c,bd)<<" branches";bool all=true;
 for(int t:bt){log<<"BRANCH "<<t<<" "<<R.L.rows[bd]<<"\n";Game g(ext(seed(m),t),log,stem+"-"+to_string(t)+".paths",&R,t);
   g.req.push_back({g.L.idx[code(R.L.rows[bd])],12});int z=g.solve();all&=bool(z);
   cout<<" "<<t<<":"<<z<<":"<<g.ph<<":"<<g.maxq<<":"<<g.finalstates;}
 cout<<(all?" CLOSED":" OPEN")<<"\n";
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix="p8-singleton-") as dirname:
    wd=Path(dirname);(wd/"g.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(wd/"g.cpp"),"-o",str(wd/"g")],check=True)
    rep={min(orbit(m)) for m in pending}
    order=sorted(rep,key=lambda m:(m not in (63,1023),-len(orbit(m)),m))
    won=[];surv=[];timeouts=[];examples=0
    for m in order:
        if time.monotonic()-start>242:break
        try:
            text=subprocess.check_output([str(wd/"g"),str(m),dirname],text=True,timeout=32).strip()
        except subprocess.TimeoutExpired:
            timeouts.append(m);continue
        loss=text.startswith("ROOT") or text.endswith("CLOSED")
        (won if loss else surv).extend(orbit(m))
        if loss or m in (63,1023):
            print(text,flush=True)
            if loss and examples<2:
                lines=(wd/f"{m}.trace").read_text().splitlines()
                print("Phases / selected loss moves",[s for s in lines if s.startswith(("F ","BRANCH ","L "))],flush=True)
                examples+=1
        if (len(won)+len(surv))%12<len(orbit(m)):print("progress",m,len(won),len(surv),round(time.monotonic()-start,1),flush=True)
    print("New excluded labels",sorted(won),"\nSurvived",sorted(surv),"\nTimeouts",timeouts,
          "\nNot completed reps",sorted(rep-set(won)-set(surv)),"\nSeconds",round(time.monotonic()-start,1),flush=True)
```
