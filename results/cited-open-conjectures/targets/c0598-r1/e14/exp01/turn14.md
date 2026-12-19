```python
from itertools import combinations
from pathlib import Path
import base64, gzip, hashlib, shutil, subprocess, tempfile, time

# Complete the all-ties test using only the stated one-witness relaxation.
# No support pruning, inherited losses, or transfer between witnesses.
first_open = set(map(int, "11 15 31 47 63 74 75 79 95 110 111 119 126 127 143 175 191 238 239 247 254 255 269 271 328 329 330 331 333 335 351 364 365 366 367 375 380 382 383 397 399 461 463 492 493 494 495 503 508 510 511 523 527 539 543 571 575 586 587 591 603 607 622 623 635 638 639 777 779 781 783 799 813 827 831 840 841 842 843 845 847 856 858 859 863 873 876 877 878 879 891 892 894 895 905 909 911 937 941 959 968 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
ledger_open = set(map(int, "63 126 127 175 191 254 255 364 365 366 367 380 382 383 397 399 461 492 493 494 495 508 510 511 607 622 638 639 781 783 841 843 845 847 858 859 863 876 877 878 879 891 892 894 895 905 909 911 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
pairs = list(combinations(range(5), 2))
def orbit(m):
    def E(i,j): return 5 in (i,j) or (m >> pairs.index(tuple(sorted((i,j)))) & 1)
    if not all(E(0,j) for j in range(1,6)): return (m,)
    h = sum(1<<k for k,(i,j) in enumerate(pairs) if E(5-i,5-j))
    return tuple(sorted({m,h}))

src = r'''
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using C=array<int,5>;using U=uint64_t;using B=vector<U>;using G=vector<int>;
int bit(int x){return 1<<x;}
void sb(B& b,int i){b[i/64]|=U(1)<<(i%64);}
bool has(B const& b,int i){return (b[i/64]>>(i%64))&1;}
template<class F> void each(B const& b,F f){for(int w=0;w<int(b.size());w++){U q=b[w];while(q){int j=countr_zero(q);q&=q-1;f(64*w+j);}}}
int enc(C c){int k=0;for(int x:c)k=16*k+x;return k;}
string fmt(C c){ostringstream s;for(int j=0;j<5;j++)s<<(j?",":"")<<c[j];return s.str();}
G seed(int m){G a(12);auto edge=[&](int i,int j){a[i]|=bit(j);a[j]|=bit(i);};
 for(int i=0;i<6;i++)edge(i,i+1);for(int i=0;i<5;i++){edge(i,i+7);edge(6,i+7);}
 int k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,k++)if(m&bit(k))edge(7+i,7+j);return a;}
G ext(G a,int t){int n=a.size();for(int i=0;i<n;i++)if(t&bit(i))a[i]|=bit(n);a.push_back(t);return a;}
struct Path{int u,closed;vector<int> v;};
struct R{int u,x,y;array<int,8> p;};
struct Patterns{
 vector<R> one,two;vector<char> good;
 Patterns(G const& a){
  int n=a.size(),full=bit(n)-1;array<vector<Path>,8> paths;paths[0].push_back({0,0,{}});
  function<void(vector<int>&,int,int,int)> walk=[&](vector<int>& p,int u,int closed,int avail){
   int v=p.back(),k=p.size();if(k==8)throw logic_error("named base contains P8");paths[k].push_back({u,closed,p});
   for(int q=avail&a[v];q;q&=q-1){int x=countr_zero(unsigned(q));p.push_back(x);
    walk(p,u|bit(x),closed|bit(x)|a[x],avail&~a[v]);p.pop_back();}
  };
  for(int i=0;i<n;i++){vector<int> p={i};walk(p,bit(i),bit(i)|a[i],full^bit(i));}
  for(int fresh=1;fresh<=2;fresh++){
   set<tuple<int,int,int>> seen;auto& out=fresh==1?one:two;
   for(int l=0;l<=8-fresh;l++)for(auto const& L:paths[l])for(auto const& T:paths[8-fresh-l]){
    if(L.closed&T.u)continue;
    int u=L.u|T.u,x=L.v.empty()?0:bit(L.v.back()),y=T.v.empty()?0:bit(T.v.front());
    if(fresh==1){x|=y;y=0;}if(!seen.emplace(u,x,y).second)continue;
    vector<int> p=L.v;p.push_back(n);if(fresh==2)p.push_back(n+1);p.insert(p.end(),T.v.begin(),T.v.end());
    array<int,8> w;copy(p.begin(),p.end(),w.begin());
    for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
     int v=min(w[i],w[j]),z=max(w[i],w[j]);bool e=v==n?true:z==n+1?(y>>v&1):z==n?(x>>v&1):(a[v]>>z&1);
     if(e!=(j==i+1))throw logic_error("invalid path clause");}
    out.push_back({u,x,y,w});
   }
   sort(out.begin(),out.end(),[](auto const& x,auto const& y){return tie(x.u,x.x,x.y)<tie(y.u,y.x,y.y);});
  }
  good.assign(full+1,1);for(auto const& r:one){int f=full^r.u;for(int s=f;;s=(s-1)&f){good[s|r.x]=0;if(!s)break;}}
 }
 void save(ostream& o)const{for(auto v:{&one,&two})for(auto const& r:*v){
  o<<(v==&one?1:2)<<" "<<r.u<<" "<<r.x<<" "<<r.y;for(int x:r.p)o<<" "<<x;o<<"\n";}}
};
vector<pair<C,int>> required(){
 vector<pair<C,int>> r={{{0,1,2,3,4},6}};for(int h=0;h<5;h++){C c{};int j=0;for(int i=0;i<6;i++)if(i!=h)c[j++]=i;r.push_back({c,7+h});}return r;
}
template<class F> void moves(G const& a,C c,F f){C mv{};function<void(int)> search=[&](int j){
 if(j==5){C d=mv;sort(d.begin(),d.end());f(d,mv);return;}
 for(int b=a[c[j]]|bit(c[j]);b;b&=b-1){mv[j]=countr_zero(unsigned(b));search(j+1);}};search(0);}
struct Choice{C c,d,mv;int r;vector<int> ts;};
vector<Choice> choices(G const& a,Patterns const& pats){
 auto const& g=pats.good;vector<int> sub(g.begin(),g.end());
 for(int i=0;i<12;i++)for(int t=0;t<4096;t++)if(t&bit(i))sub[t]+=sub[t^bit(i)];
 int best=4097;vector<Choice> v;
 for(auto [c,r]:required()){
  set<C> used;
  moves(a,c,[&](C d,C mv){if(!used.insert(d).second)return;int V=0,G=0;
   for(int i:d){V|=bit(i);G|=bit(i)|a[i];}if((a[r]|bit(r))&~G)return;
   int f=4095^V,k=sub[f]-sub[f&~bit(r)];if(k>best)return;if(k<best){best=k;v.clear();}
   vector<int> ts;for(int s=f;;s=(s-1)&f){if(g[s]&&(s&bit(r)))ts.push_back(s);if(!s)break;}
   reverse(ts.begin(),ts.end());if(int(ts.size())!=k)throw logic_error("domain");
   v.push_back({c,d,mv,r,move(ts)});
  });}
 sort(v.begin(),v.end(),[](auto const& x,auto const& y){return tie(x.r,x.d,x.c,x.mv)<tie(y.r,y.d,y.c,y.mv);});
 set<pair<C,vector<int>>> seen;vector<Choice> out;for(auto &u:v)if(seen.emplace(u.d,u.ts).second)out.push_back(u);
 return out;
}
struct H{size_t operator()(B const& b)const{U h=7;for(U x:b)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
struct Pool{unordered_map<B,int,H> map;vector<B const*> a;unordered_map<U,int> mem;
 int put(B b){auto v=map.emplace(move(b),int(a.size()));if(v.second)a.push_back(&v.first->first);return v.first->second;}
 int meet(int x,int y){if(x==y)return x;if(x>y)swap(x,y);U k=(U(x)<<32)|unsigned(y);
  auto it=mem.find(k);if(it!=mem.end())return it->second;B const& s=*a[x];B const& t=*a[y];
  B b(s.size());bool sx=true,sy=true;for(int w=0;w<int(b.size());w++){b[w]=s[w]&t[w];sx&=b[w]==s[w];sy&=b[w]==t[w];}
  int z=sx?x:sy?y:put(move(b));mem.emplace(k,z);return z;}
};
struct Link{int v,g[13];};
struct Layout{vector<C> rows;vector<int> idx;array<vector<Link>,5> links;
 Layout():idx(1<<20,-1){array<vector<vector<int>>,6> F;F[0].push_back({});
  for(int j=1;j<=5;j++)for(auto const& d:F[j-1])for(int x=d.empty()?0:d.back();x<13;x++){auto q=d;q.push_back(x);F[j].push_back(move(q));}
  for(auto &d:F[5]){C c;copy(d.begin(),d.end(),c.begin());idx[enc(c)]=rows.size();rows.push_back(c);}
  auto prev=idx;for(int j=4;j>=0;j--){vector<int> next(1<<20,-1);
   for(auto &d:F[j])for(auto &s:F[5-j]){C c;copy(d.begin(),d.end(),c.begin());copy(s.begin(),s.end(),c.begin()+j);
    Link L{};L.v=s[0];next[enc(c)]=links[4-j].size();
    for(int x=0;x<13;x++){C b=c;b[j]=x;sort(b.begin(),b.begin()+j+1);L.g[x]=prev[enc(b)];}
    links[4-j].push_back(L);}prev.swap(next);}
 }};
struct Result{vector<unsigned short> live;int lost;};
Result game(Layout const& L,G const& a,int certd=-1,ostream* log=nullptr){
 Patterns patt(a);auto const& g=patt.good;vector<int> id(8192,-1),label(13);
 iota(label.begin(),label.end(),0);for(int t=0;t<8192;t++)if(g[t]){id[t]=label.size();label.push_back(t+13);}
 int n=label.size(),W=(n+63)/64;B full(W,~U(0));if(n%64)full.back()=(U(1)<<(n%64))-1;
 vector<B> edge(n,B(W));unordered_map<int,pair<vector<int>,B>> group;int last=-1;
 for(auto &r:patt.two){if(r.u!=last){last=r.u;group.clear();}
  for(int h:{r.x,r.y})if(!group.count(h)){auto &v=group[h];v.second.assign(W,0);int f=8191^r.u;
   for(int s=f;;s=(s-1)&f){int i=id[s|h];if(i>=0){v.first.push_back(i);sb(v.second,i);}if(!s)break;}}
  auto &b=group[r.y].second;for(int i:group[r.x].first)for(int w=0;w<W;w++)edge[i][w]|=b[w];}
 vector<vector<int>> nb(13);
 for(int i=13;i<n;i++){for(int w=0;w<W;w++)edge[i][w]=full[w]&~edge[i][w];edge[i][0]=(edge[i][0]&~U(8191))|unsigned(label[i]-13);sb(edge[i],i);}
 for(int i=0;i<13;i++){for(int j=0;j<13;j++)if(i==j||(a[i]&bit(j))){sb(edge[i],j);nb[i].push_back(j);}
  for(int k=13;k<n;k++)if((label[k]-13)&bit(i))sb(edge[i],k);}
 Pool p;vector<int>S;for(auto c:L.rows){B b=full;for(int v:c)for(int w=0;w<W;w++)b[w]&=~edge[v][w];S.push_back(p.put(move(b)));}
 vector<vector<int>> hist,rr;unordered_map<int,int> rc;
 while(true){vector<int> R;for(int s:S){auto it=rc.find(s);if(it==rc.end()){B b(W);
    each(*p.a[s],[&](int i){for(int w=0;w<W;w++)b[w]|=edge[i][w];});it=rc.emplace(s,p.put(move(b))).first;}R.push_back(it->second);}
  if(log){hist.push_back(S);rr.push_back(R);}
  for(auto &ls:L.links){vector<int>T;T.reserve(ls.size());for(auto &l:ls){int z=-1;for(int x:nb[l.v]){int i=R[l.g[x]];z=z<0?i:p.meet(z,i);}T.push_back(z);}R.swap(T);}
  for(int i=0;i<int(S.size());i++)R[i]=p.meet(R[i],S[i]);if(S==R)break;S.swap(R);}
 Result res;res.lost=0;for(int s:S)res.live.push_back((*p.a[s])[0]&8191);
 auto q=required();for(int h=0;h<6;h++)if(!(res.live[L.idx[enc(q[h].first)]]&bit(q[h].second)))res.lost|=bit(h);
 if(log){q.push_back({L.rows[certd],12});int best=999,h0=-1;
  for(int h=0;h<7;h++){int row=L.idx[enc(q[h].first)],r=q[h].second;
   if(has(*p.a[S[row]],r))continue;int j=0;while(has(*p.a[hist[j][row]],r))j++;if(j<best){best=j;h0=h;}}
  if(h0<0)throw logic_error("no required loss");
  set<pair<int,int>> seen;function<void(int,int)> prove=[&](int row,int r){if(!seen.emplace(row,r).second)return;
   int j=0;while(has(*p.a[hist.at(j)[row]],r))j++;C move{};int d0=-1,k0=100000;B kids;
   moves(a,L.rows[row],[&](C D,C mv){int d=L.idx[enc(D)];if(!k0||has(*p.a[rr[j-1][d]],r))return;
    B b=*p.a[hist[0][d]];int k=0;for(int w=0;w<W;w++){b[w]&=edge[r][w];k+=popcount(b[w]);}
    if(k<k0){k0=k;d0=d;move=mv;kids.swap(b);}});
   if(d0<0)throw logic_error("no eliminating move");
   *log<<"P "<<j<<" "<<fmt(L.rows[row])<<" "<<label[r]<<" "<<fmt(move)<<"\n";each(kids,[&](int x){
    if(has(*p.a[hist[j-1][d0]],x))throw logic_error("bad child rank");prove(d0,x);});};
  prove(L.idx[enc(q[h0].first)],q[h0].second);*log<<"PATHS\n";patt.save(*log);
 }
 return res;
}
int main(int argc,char** argv){
 int m=stoi(argv[1]);string dir=argv[2];G a=seed(m);Patterns patt(a);auto cs=choices(a,patt);Layout L;map<int,Result> cache;
 int tries=0;for(auto &v:cs){bool ok=true;int d=L.idx[enc(v.d)];tries++;
  for(int t:v.ts){if(!cache.count(t))cache.emplace(t,game(L,ext(a,t)));auto &res=cache.at(t);
   if(!res.lost&&(res.live[d]&bit(12))){ok=false;break;}}
  if(!ok)continue;
  cout<<"CLOSED "<<m<<" choices "<<tries<<"/"<<cs.size()<<" games "<<cache.size()<<" "<<fmt(v.c)<<";"<<v.r<<"->"<<fmt(v.mv)<<" types";
  ofstream root(dir+"/"+to_string(m)+"-root");root<<fmt(v.c)<<" "<<v.r<<" "<<fmt(v.mv)<<"\n";patt.save(root);
  for(int t:v.ts){auto &res=cache.at(t);int loss=res.lost|((res.live[d]&bit(12))?0:64);
    cout<<" "<<t<<":"<<loss;ofstream cert(dir+"/"+to_string(m)+"-"+to_string(t));game(L,ext(a,t),d,&cert);}
  cout<<"\n";return 0;
 }
 cout<<"OPEN "<<m<<" choices "<<tries<<" games "<<cache.size()<<"\n";
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix="p8-min-ties-") as dirname:
    wd=Path(dirname)
    (wd/"t.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++20",str(wd/"t.cpp"),"-o",str(wd/"t")],check=True)
    rep={min(orbit(m)) for m in first_open}
    order=sorted(rep,key=lambda m:(m!=571,m not in ledger_open,-len(orbit(m)),m))
    closed=[];surv=[];moves=0;games=0;done=[]
    for m in order:
        if time.monotonic()-start>247:break
        line=subprocess.check_output([str(wd/"t"),str(m),dirname],text=True).strip()
        tok=line.split();moves+=int(tok[3].split("/")[0]);games+=int(tok[5])
        ok=tok[0]=="CLOSED";(closed if ok else surv).extend(orbit(m));done.append(m)
        if ok:
            print(line,flush=True)
            if m in ledger_open:
                records=[line]
                for f in sorted(wd.glob(f"{m}-*")):
                    if f.name.endswith("-root"):continue
                    rows=f.read_text().split("PATHS\n",1)[0].strip().splitlines()
                    records.extend([f.name,*rows])
                data=("\n".join(records)+"\n").encode()
                print("Portable strategy rows (gzip/base85; paths reproducible by checking the indicated extensions)",
                      hashlib.sha256(data).hexdigest(),base64.b85encode(gzip.compress(data,mtime=0)).decode(),flush=True)
        if m==571:assert ok
        if len(done)%24==0:print("progress",len(done),round(time.monotonic()-start,1),flush=True)
    print("Additional labels closed by plain tied choices:",sorted(closed))
    print("New against the combined 965 exclusions:",sorted(set(closed)&ledger_open))
    print("Unresolved by plain ties:",sorted(surv))
    print("Unfinished reps:",order[len(done):],"\nEvaluated choices/distinct witness games:",moves,games,
          "\nSeconds:",round(time.monotonic()-start,1),flush=True)
```
