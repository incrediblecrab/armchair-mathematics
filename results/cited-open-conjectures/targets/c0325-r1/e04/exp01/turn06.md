```python
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import base64, json, zlib, subprocess, time
from pysat.solvers import Solver
from pysat.formula import IDPool

blob="eNptUkuuxDAIuxCLAOF3lqr3v8ZzGjJvRuoiwsLEGJLruoLE5KaLmYQpBtmYZIKjwNM2hTyrvnBNiNXbxaKJu0niTLMcFM5MsgjyudqipxoFFKD0W5Io4a2SSZXESDOUVIy00IhRBoFkR5kGTaEUlIGGF5VCGbywPb5CfauVUGFsKGrWR8UzQduAHLE5eCVdozS/rwOIw4XS9H/OZS5OMAHaghPkOcAJhYx9D+484A7SaPtynXsAmGPln4oeMb9oieNh99n+YQ779EKfAaeCY71XITP52mvwy5Opr6Xl2zOgjvV51tX9+TTrIbD2Vb+WDAdIXvgStGaGgY7aEQpPtI7eMTpmx+rI4wA+QA7QA44oH1X2bsdbFzucB5xUtUcAOUA/mXHQI3Xff2j4q9w="
rich,pairs=json.loads(zlib.decompress(base64.b64decode(blob)))
def skeleton(n,rich):
    p=1<<n
    fl=list(rich)
    for i,j in combinations(range(n+1),2):
        s=(1<<i)|(1<<j)
        if all(e&s!=s for e in rich):fl.append(s)
    f=[e^p for e in fl if e&p]
    l=sorted((e for e in fl if not e&p),key=lambda e:(-e.bit_count(),e))
    sig=[(next(e.bit_count() for e in f if e>>i&1),
          tuple(sorted(e.bit_count() for e in l if e>>i&1))) for i in range(n)]
    groups=[tuple(i for i,s in enumerate(sig) if s==t) for t in sorted(set(sig))]
    aut=[]
    def rel(e,u):return sum(1<<j for i,j in enumerate(u) if e>>i&1)
    for g in product(*(permutations(t) for t in groups)):
        u=list(range(n))
        for dom,img in zip(groups,g):
            for i,j in zip(dom,img):u[i]=j
        if {rel(e,u) for e in f}!=set(f):continue
        image=[rel(e,u) for e in l]
        if set(image)!=set(l):continue
        aut.append(u+[image.index(e) for e in l])
    return f,l,aut

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
struct Perm{V pt,inv;};
struct Sk{int n;V l,f;vector<Perm> g;};
Sk read(int n){
 Sk s;s.n=n;int nf,nl,ng;cin>>nf>>nl>>ng;s.f.resize(nf);s.l.resize(nl);
 for(int &v:s.f)cin>>v;for(int &v:s.l)cin>>v;
 while(ng--){Perm q;q.pt.resize(n);q.inv.resize(nl);for(int &v:q.pt)cin>>v;for(int &v:q.inv)cin>>v;s.g.push_back(q);}return s;
}
int pc(int m){return __builtin_popcount((unsigned)m);}
int bit(int m){return __builtin_ctz((unsigned)m);}
Sk A,B;V w,v,cap,occ,allow,held;
vector<pair<int,int>> stab;
long long orbitA,total,labeled,weak,weaklab;
V sample;uint64_t best;
const int N=17;
using Row=array<uint64_t,11>;
struct GF{
 array<Row,681> piv{};array<bool,681> active{};
 bool add(Row r){
  for(int j=10;j>=0;j--)while(r[j]){
   int k=63-__builtin_clzll(r[j]),i=j*64+k;
   if(!i)return false;
   if(!active[i]){active[i]=true;piv[i]=r;return true;}
   for(int t=0;t<=j;t++)r[t]^=piv[i][t];
  }
  return true;
 }
};
// Determinant signs use sorted triples. For any ordered collinear i,j,k
// and exterior x, the ratio det(i,j,x)/det(i,k,x) has sign independent of x.
int tid[N][N][N];
bool parity(const V& L){
 GF g;
 for(int e:L){
  if(pc(e)<3)continue;
  int i=bit(e),j=bit(e^(1<<i));
  int h=bit(((1<<N)-1)^e);
  for(int ab=e;ab;ab&=ab-1){
   int a=bit(ab);
   for(int bb=e&~((2<<a)-1);bb;bb&=bb-1){
    int b=bit(bb);if(a==i&&b==j)continue;
    int uh=tid[i][j][h],vh=tid[a][b][h];
    // Both ordered pairs define the same line, even when disjoint.
    for(int xx=(((1<<N)-1)^e)^(1<<h);xx;xx&=xx-1){
     int x=bit(xx),u=tid[i][j][x],v=tid[a][b][x];Row r{};
     r[0]=(uh<0)^(vh<0)^(u<0)^(v<0);
     for(int t:{abs(uh),abs(vh),abs(u),abs(v)})r[t/64]^=1ULL<<(t%64);
     if(!g.add(r))return false;
    }
   }
  }
 }
 return true;
}
void finish(){
 int eq=0;
 for(auto [r,b]:stab){
  bool same=true;
  for(unsigned k=0;k<v.size();k++){
   int h=A.g[r].pt[v[B.g[b].inv[k]]];
   if(h<v[k])return;
   if(h>v[k]){same=false;break;}
  }
  eq+=same;
 }
 total++;long long mult=A.g.size()*B.g.size()/eq;labeled+=mult;
 V L;for(unsigned i=0;i<A.l.size();i++)L.push_back(A.l[i]|(1<<(7+w[i])));
 for(unsigned i=0;i<B.l.size();i++)L.push_back((B.l[i]<<7)|(1<<v[i]));
 for(int e:A.f)L.push_back((1<<16)|e);
 for(int e:B.f)L.push_back((1<<16)|(e<<7));
 if(!parity(L))return;
 weak++;weaklab+=mult;uint64_t h=1469598103934665603ULL;
 for(int e:L)h=(h^(unsigned)e)*1099511628211ULL;
 if(sample.empty()||h<best){sample=L;best=h;}
}
void blue(int todo,int seen){
 if(!todo){if(seen==127)finish();return;}
 int bestD=0,bestK=-1,all=seen,low=11;
 for(int jj=todo;jj;jj&=jj-1){
  int k=bit(jj),dom=allow[k];
  for(int ii=dom;ii;ii&=ii-1){int i=bit(ii);if(held[i]&B.l[k])dom^=1<<i;}
  if(!dom)return;all|=dom;
  if(pc(dom)<low){bestD=dom;bestK=k;low=pc(dom);}
 }
 if(all!=127||pc(127^seen)>pc(todo))return;
 for(int ii=bestD;ii;ii&=ii-1){
  int i=bit(ii);v[bestK]=i;held[i]^=B.l[bestK];
  blue(todo^(1<<bestK),seen|(1<<i));held[i]^=B.l[bestK];
 }
}
void red(int k,int seen,const V& fix){
 if(pc(511^seen)>(int)w.size()-k)return;
 if(k==(int)w.size()){
  for(unsigned t=0;t<B.l.size();t++){
   int m=127;for(int e=B.l[t];e;e&=e-1)m&=~occ[bit(e)];
   if(!(allow[t]=m))return;
  }
  stab.clear();
  for(unsigned r=0;r<A.g.size();r++)for(unsigned b=0;b<B.g.size();b++){
   bool same=true;for(unsigned i=0;i<w.size();i++){
    int h=B.g[b].pt[w[A.g[r].inv[i]]];
    if(h<w[i])return;
    if(h>w[i]){same=false;break;}
   }
   if(same)stab.emplace_back(r,b);
  }
  orbitA++;blue((1<<v.size())-1,0);return;
 }
 int skip=0;
 for(int j=0;j<9;j++){
  if((skip>>j&1)||(occ[j]&A.l[k])||pc(occ[j]|A.l[k])>cap[j])continue;
  V next;for(int b:fix){int x=B.g[b].pt[j];skip|=1<<x;if(x==j)next.push_back(b);}
  w[k]=j;occ[j]^=A.l[k];red(k+1,seen|(1<<j),next);occ[j]^=A.l[k];
 }
}
int main(){
 int t=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
  ++t;tid[i][j][k]=tid[j][k][i]=tid[k][i][j]=t;
  tid[i][k][j]=tid[j][i][k]=tid[k][j][i]=-t;
 }
 int id;while(cin>>id){
  A=read(7);B=read(9);w.assign(A.l.size(),0);v.assign(B.l.size(),0);
  occ.assign(9,0);cap.assign(9,7);for(int e:B.l)for(int j=0;j<9;j++)cap[j]-=e>>j&1;
  allow.assign(v.size(),0);held.assign(7,0);V fix;for(unsigned j=0;j<B.g.size();j++)fix.push_back(j);
  sample.clear();orbitA=total=labeled=weak=weaklab=0;red(0,0,fix);
  cout<<id<<" "<<orbitA<<" "<<total<<" "<<labeled<<" "<<weak<<" "<<weaklab<<" :";
  for(int e:sample)cout<<" "<<e;cout<<endl;
 }
}
'''
def encode(sk):
    f,l,g=sk
    return " ".join(map(str,[len(f),len(l),len(g)]+f+l+[v for perm in g for v in perm]))
args=[]
for ix,(i,j,_) in enumerate(pairs):
    args.append(f"{ix} {encode(skeleton(7,rich[i]))} {encode(skeleton(9,rich[j]))}")
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"p.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","p.cpp","-o","p"],cwd=td,check=True)
    start=time.monotonic()
    try:
        out=subprocess.run([str(path/"p")],input="\n".join(args),capture_output=True,text=True,timeout=247,check=True).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout.decode() if isinstance(e.stdout,bytes) else (e.stdout or "")
        print("partial enumeration; only complete rows follow")
print("seconds",round(time.monotonic()-start,2))
sums=Counter()
for line in out.splitlines():
    hdr,rep=line.split(":")
    idx,partial,tot,lab,w,wl=map(int,hdr.split())
    print("pair",idx,"partial red orbits/full orbits/labeled/weakly consistent orbits/labeled:",partial,tot,lab,w,wl)
    sums.update(dict(complete_pairs=1,orbits=tot,labeled=lab,parity_pass=w,parity_pass_labeled=wl))
    if rep.strip():print("one parity-surviving cover",rep)
print("totals",dict(sums))
```
