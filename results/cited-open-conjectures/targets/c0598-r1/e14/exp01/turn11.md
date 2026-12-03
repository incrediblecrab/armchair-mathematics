```python
from itertools import combinations, product
from pathlib import Path
import subprocess, shutil, tempfile, time
import numpy as np

pending = [63,126,127,175,191,254,255,364,365,366,367,380,382,383,397,399,461,492,493,494,495,508,510,511,607,622,638,639,781,783,841,843,845,847,858,859,863,876,877,878,879,891,892,894,895,905,909,911,969,973,975,1001,1004,1005,1006,1007,1020,1022,1023]
pairs = list(combinations(range(5), 2))
def orbit(m):
    def E(i,j): return 5 in (i,j) or (m >> pairs.index(tuple(sorted((i,j)))) & 1)
    if not all(E(0,j) for j in range(1,6)): return (m,)
    h=sum(1<<k for k,(i,j) in enumerate(pairs) if E(5-i,5-j))
    return tuple(sorted({m,h}))

# Refine the meaning of "feasible unnamed transition" without naming another
# vertex. If every host needs a reply of a type in d, types a,b cannot coexist
# when no member of d is compatible with BOTH. A singleton d can therefore
# remove types; a nonsingleton d can remove edges even when neither endpoint
# can be removed. Recompute the game after each such refinement.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using B=vector<U>;using G=vector<int>;using C=array<int,5>;
int low(int x){return __builtin_ctz(x);}
int wt(B const& b){int k=0;for(U x:b)k+=__builtin_popcountll(x);return k;}
bool has(B const& b,int i){return (b[i>>6]>>(i&63))&1;}
void sb(B& b,int i){b[i>>6]|=U(1)<<(i&63);}
template<class F> void each(B const& b,F f){for(int w=0;w<int(b.size());w++){U q=b[w];while(q){int j=__builtin_ctzll(q);q&=q-1;f(64*w+j);}}}
struct H{size_t operator()(B const& b)const{U h=7;for(U x:b)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
struct Pool{unordered_map<B,int,H> map;vector<B const*> a;unordered_map<U,int> mem;
 int put(B b){auto v=map.emplace(move(b),int(a.size()));if(v.second)a.push_back(&v.first->first);return v.first->second;}
 int meet(int x,int y){if(x==y)return x;if(x>y)swap(x,y);U k=(U(x)<<32)|unsigned(y);
  auto it=mem.find(k);if(it!=mem.end())return it->second;B const& s=*a[x];B const& t=*a[y];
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
    Link L{};L.v=s[0];next[code(c)]=links[4-j].size();
    for(int x=0;x<n;x++){C b=c;b[j]=x;sort(b.begin(),b.begin()+j+1);L.g[x]=prev[code(b)];}
    links[4-j].push_back(L);}prev.swap(next);}
 }};
G seed(int m){G a(12);auto edge=[&](int i,int j){a[i]|=1<<j;a[j]|=1<<i;};
 for(int i=0;i<6;i++)edge(i,i+1);for(int i=0;i<5;i++){edge(i,i+7);edge(6,i+7);}
 int k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,k++)if(m>>k&1)edge(i+7,j+7);return a;}
G ext(G a,int t){int n=a.size();for(int i=0;i<n;i++)if(t>>i&1)a[i]|=1<<n;a.push_back(t);return a;}
struct Rule{int u,x,y,z;};
vector<Rule> rules(G const& a,int extra,ostream& log){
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
    rs.push_back({u,x,y,z});log<<extra<<" "<<u<<" "<<x<<" "<<y<<" "<<z;for(int v:p)log<<" "<<v;log<<"\n";
   }}}while(next_permutation(perm.begin(),perm.end()));
 }return rs;
}
vector<char> single(int n,vector<Rule> const& one){
 int full=(1<<n)-1;vector<char> good(full+1,1);
 for(auto r:one){int f=full^r.u;for(int s=f;;s=(s-1)&f){good[s|r.x]=0;if(!s)break;}}return good;
}
struct Obl{C c;int r;};
vector<Obl> base(){
 vector<Obl> q={{{0,1,2,3,4},6}};for(int h=0;h<5;h++){C c;int j=0;for(int i=0;i<6;i++)if(i!=h)c[j++]=i;q.push_back({c,7+h});}return q;
}
template<class F> void moves(G const& a,C c,F f){C mv;function<void(int)> g=[&](int j){if(j==5){C D=mv;sort(D.begin(),D.end());f(D,mv);return;}
 for(int b=a[c[j]]|1<<c[j];b;b&=b-1){mv[j]=low(b);g(j+1);}};g(0);}
struct Choice{C c,mv,D;int r;vector<int> ts;};
Choice pick(G const& a,ostream& pf){
 int n=12,full=4095;auto good=single(n,rules(a,1,pf));vector<int> sub(good.begin(),good.end());
 for(int i=0;i<n;i++)for(int j=0;j<=full;j++)if(j>>i&1)sub[j]+=sub[j^(1<<i)];
 using Key=tuple<int,int,C,C,C>;Key best{99999,-1,{},{},{}};Choice out{};
 for(auto [c,r]:base())moves(a,c,[&](C D,C mv){int V=0,guard=0;for(int v:D){V|=1<<v;guard|=a[v]|1<<v;}
  if((a[r]|1<<r)&~guard)return;int f=full^V,k=sub[f]-sub[f&~(1<<r)];Key key{k,r,D,c,mv};
  if(key<best){best=key;out={c,mv,D,r,{}};for(int t=0;t<=full;t++)if(good[t]&&(t>>r&1)&&!(t&V))out.ts.push_back(t);}
 });if(!out.ts.size())throw logic_error("expected positive minimum");return out;
}
struct Dom{int h,d;C mv;vector<int> x;};
int game(Layout& L,G const& a,vector<Obl> q,string stem,ostream& log,int &ph,long long &cnt){
 int n=13,full=8191;ofstream paths(stem+".paths");auto good=single(n,rules(a,1,paths));auto two=rules(a,2,paths);paths.close();
 vector<int> id(8192,-1),label(13);iota(label.begin(),label.end(),0);
 for(int t=0;t<=full;t++)if(good[t]){id[t]=label.size();label.push_back(13+t);}
 int N=label.size(),W=(N+63)/64;B all(W,~U(0));if(N%64)all.back()=(U(1)<<(N%64))-1;
 vector<B> edge(N,B(W)),co(N,B(W));int last=-1;unordered_map<int,pair<vector<int>,B>> group;
 for(auto r:two){
  if(r.u!=last){group.clear();last=r.u;}
  for(int h:{r.x,r.y})if(!group.count(h)){auto &g=group[h];g.second.assign(W,0);int f=full^r.u;
   for(int s=f;;s=(s-1)&f){int i=id[s|h];if(i>=0){g.first.push_back(i);sb(g.second,i);}if(!s)break;}}
  auto &M=r.z?edge:co;B const& b=group[r.y].second;for(int i:group[r.x].first)for(int w=0;w<W;w++)M[i][w]|=b[w];}
 for(int i=n;i<N;i++){for(int w=0;w<W;w++){co[i][w]=all[w]&~(co[i][w]&edge[i][w]);edge[i][w]=all[w]&~edge[i][w];}
  edge[i][0]=(edge[i][0]&~U(full))|unsigned(label[i]-n);sb(edge[i],i);sb(co[i],i);}
 vector<vector<int>> nb(n);for(int i=0;i<n;i++){
  for(int j=0;j<n;j++)if(i==j||(a[i]>>j&1)){nb[i].push_back(j);sb(edge[i],j);}
  for(int j=n;j<N;j++)if((label[j]-n)>>i&1)sb(edge[i],j);}
 vector<vector<pair<int,C>>> dest;for(auto [c,r]:q){vector<pair<int,C>> ds;vector<char> seen(L.rows.size());
  moves(a,c,[&](C d,C mv){int i=L.idx[code(d)];if(!seen[i]){seen[i]=1;ds.push_back({i,mv});}});dest.push_back(move(ds));}
 vector<B> upper;for(auto c:L.rows){B b=all;for(int v:c)for(int w=0;w<W;w++)b[w]&=~edge[v][w];upper.push_back(move(b));}
 for(ph=0;;ph++){
  B allowed=all;for(int i=n;i<N;i++)if(!has(co[i],i))allowed[i/64]&=~(U(1)<<(i%64));
  Pool p;vector<int>S;for(auto &b:upper){for(int w=0;w<W;w++)b[w]&=allowed[w];S.push_back(p.put(b));}
  unordered_map<int,int> rc;vector<vector<int>> hist,RR;
  while(true){vector<int> R;for(int s:S){auto it=rc.find(s);if(it==rc.end()){B b(W);
      each(*p.a[s],[&](int i){for(int w=0;w<W;w++)b[w]|=edge[i][w];});it=rc.emplace(s,p.put(move(b))).first;}R.push_back(it->second);}
   hist.push_back(S);RR.push_back(R);
   for(auto &ls:L.links){vector<int>T;T.reserve(ls.size());for(auto &l:ls){int z=-1;for(int x:nb[l.v]){int i=R[l.g[x]];z=z<0?i:p.meet(z,i);}T.push_back(z);}R.swap(T);}
   for(int i=0;i<int(S.size());i++)R[i]=p.meet(R[i],S[i]);if(S==R)break;S.swap(R);}
  int lost=0;cnt=0;for(int s:S)cnt+=wt(*p.a[s]);for(int h=0;h<int(q.size());h++)if(!has(*p.a[S[L.idx[code(q[h].c)]]],q[h].r))lost|=1<<h;
  log<<"F "<<ph<<" "<<wt(allowed)-n<<" "<<hist.size()-1<<" "<<cnt<<" "<<lost<<"\n";
  if(lost){int h=low(lost),row=L.idx[code(q[h].c)],r=q[h].r,j=0;while(has(*p.a[hist[j][row]],r))j++;
   log<<"L "<<h<<" "<<j;if(j){bool found=false;for(auto [d,mv]:dest[h])if(!has(*p.a[RR[j-1][d]],r)){log<<" "<<mv;found=true;break;}if(!found)throw logic_error("no loss move");}log<<"\n";return lost;}
  if(ph==10)return 0;
  vector<Dom> ds;set<vector<int>> seen;
  for(int h=0;h<int(q.size());h++){int r=q[h].r;for(auto [d,mv]:dest[h]){B const& s=*p.a[S[d]];
    if(s[0]&edge[r][0]&full)continue;vector<int> v;
    for(int w=0;w<W&&v.size()<=8;w++){U z=s[w]&edge[r][w];while(z&&v.size()<=8){v.push_back(w*64+__builtin_ctzll(z));z&=z-1;}}
    if(v.empty())throw logic_error("missing domain");if(v.size()>8||!seen.insert(v).second)continue;ds.push_back({h,d,mv,move(v)});}}
  sort(ds.begin(),ds.end(),[](auto const& l,auto const& r){if(l.x.size()!=r.x.size())return l.x.size()<r.x.size();return l.x<r.x;});
  vector<vector<int>> minimal;long long changed=0;
  for(auto &d:ds){bool redundant=false;for(auto &s:minimal)if(includes(d.x.begin(),d.x.end(),s.begin(),s.end())){redundant=true;break;}
   if(redundant)continue;minimal.push_back(d.x);int k=d.x.size(),Z=1<<k;
   vector<B> unions(Z,B(W));for(int g=1;g<Z;g++){auto &v=unions[g];B const& p0=unions[g&(g-1)];B const& t=co[d.x[low(g)]];
    for(int w=0;w<W;w++)v[w]=p0[w]|t[w];}
   long long delta=0;
   for(int i=n;i<N;i++){int g=0;for(int j=0;j<k;j++)if(has(unions[1<<j],i))g|=1<<j;
    B const& permitted=unions[g];B &row=co[i];for(int w=0;w<W;w++){U bad=row[w]&~permitted[w];if(w==0)bad&=~U(full);
     if(bad){row[w]^=bad;delta+=__builtin_popcountll(bad);}}}
   if(delta){changed+=delta;log<<"D "<<d.h<<" "<<d.mv<<" "<<delta<<" :";for(int i:d.x)log<<" "<<label[i]-n;log<<"\n";}
   if(minimal.size()>=120)break;
  }
  if(!changed)return 0;
  for(int i=n;i<N;i++)for(int w=0;w<W;w++)edge[i][w]&=co[i][w];
  for(int i=0;i<int(S.size());i++)upper[i]=*p.a[S[i]];
 }
}
int main(int argc,char** argv){
 int m=stoi(argv[1]);string stem=string(argv[2])+"/"+to_string(m);ofstream pf(stem+"-root.paths"),log(stem+".trace");
 auto a=seed(m);auto choice=pick(a,pf);pf.close();Layout L(13);bool closed=true;
 cout<<m<<" C "<<choice.c<<";"<<choice.r<<" move "<<choice.mv<<" :";
 for(int t:choice.ts){log<<"B "<<t<<"\n";auto q=base();q.push_back({choice.D,12});int ph;long long count;
  int lost=game(L,ext(a,t),q,stem+"-"+to_string(t),log,ph,count);closed&=bool(lost);
  cout<<" "<<t<<"/"<<lost<<"/"<<ph<<"/"<<count;}
 cout<<(closed?" CLOSED":" OPEN")<<"\n";
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix="p8-joint-support-") as dirname:
    wd=Path(dirname);(wd/"g.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(wd/"g.cpp"),"-o",str(wd/"g")],check=True)
    rep={min(orbit(m)) for m in pending}
    assert (len(pending),len(rep))==(59,51)
    order=sorted(rep,key=lambda m:(m not in (63,1023),-len(orbit(m)),m))
    won=[];surv=[];timeouts=[]
    for m in order:
        if time.monotonic()-start>242:break
        try:
            s=subprocess.check_output([str(wd/"g"),str(m),dirname],text=True,timeout=27).strip()
        except subprocess.TimeoutExpired:
            timeouts.append(m);continue
        loss=s.endswith("CLOSED");(won if loss else surv).extend(orbit(m))
        if loss or m in (63,1023):
            print(s,flush=True)
            if loss and len(won)<=3:
                rows=(wd/f"{m}.trace").read_text().splitlines()
                print("Phases / replay moves",[x for x in rows if x.startswith(("F ","B ","L "))],flush=True)
        if (len(won)+len(surv))%12<len(orbit(m)):print("progress",m,len(won),len(surv),round(time.monotonic()-start,1),flush=True)
    print("New excluded labels",sorted(won),"\nSurvived tested constraints",sorted(surv),
          "\nTimeouts",timeouts,"\nUnfinished reps",sorted(rep-set(won)-set(surv)),"\nSeconds",round(time.monotonic()-start,1),flush=True)
```
