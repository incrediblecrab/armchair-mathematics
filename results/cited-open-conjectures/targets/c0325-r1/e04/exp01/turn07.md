```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import zlib, base64, json, subprocess, time

blob="eNptUkuuxDAIuxCLAOF3lqr3v8ZzGjJvRuoiwsLEGJLruoLE5KaLmYQpBtmYZIKjwNM2hTyrvnBNiNXbxaKJu0niTLMcFM5MsgjyudqipxoFFKD0W5Io4a2SSZXESDOUVIy00IhRBoFkR5kGTaEUlIGGF5VCGbywPb5CfauVUGFsKGrWR8UzQduAHLE5eCVdozS/rwOIw4XS9H/OZS5OMAHaghPkOcAJhYx9D+484A7SaPtynXsAmGPln4oeMb9oieNh99n+YQ779EKfAaeCY71XITP52mvwy5Opr6Xl2zOgjvV51tX9+TTrIbD2Vb+WDAdIXvgStGaGgY7aEQpPtI7eMTpmx+rI4wA+QA7QA44oH1X2bsdbFzucB5xUtUcAOUA/mXHQI3Xff2j4q9w="
rich,pairs=json.loads(zlib.decompress(base64.b64decode(blob)))
@lru_cache(None)
def skeleton(n,idx):
    rr=rich[idx]
    fl=list(rr)
    for i,j in combinations(range(n+1),2):
        s=(1<<i)|(1<<j)
        if all(e&s!=s for e in rr):fl.append(s)
    f=[e^(1<<n) for e in fl if e>>n]
    l=sorted((e for e in fl if e<1<<n),key=lambda e:(-e.bit_count(),e))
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
        if set(image)==set(l):aut.append(u+[image.index(e) for e in l])
    return " ".join(map(str,[n,len(f),len(l),len(aut)]+f+l+[v for perm in aut for v in perm]))

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
int pc(int m){return __builtin_popcount((unsigned)m);}
int bit(int m){return __builtin_ctz((unsigned)m);}
struct Perm{V pt,inv;};
struct Sk{int n,mask;V l,f;vector<Perm> g;};
Sk readsk(){
 Sk s;int nf,nl,ng;cin>>s.n>>nf>>nl>>ng;s.mask=(1<<s.n)-1;
 s.f.resize(nf);s.l.resize(nl);for(int &v:s.f)cin>>v;for(int &v:s.l)cin>>v;
 assert(nl<31);
 while(ng--){Perm q;q.pt.resize(s.n);q.inv.resize(nl);for(int &v:q.pt)cin>>v;
 for(int &v:q.inv)cin>>v;s.g.push_back(q);}return s;
}
Sk A,B;V w,v,cap,occ,allow,held;
vector<pair<int,int>> stab;
long long orbitA,total,labeled,weak,weaklab;
V representative;uint64_t bestHash;
const int N=17;
using Row=array<uint64_t,11>;
struct GF{
 array<Row,681> piv;array<bool,681> active{};
 bool add(Row r){
  for(int j=10;j>=0;j--)while(r[j]){
   int i=j*64+63-__builtin_clzll(r[j]);
   if(!i)return false;
   if(!active[i]){active[i]=true;piv[i]=r;return true;}
   for(int t=0;t<=j;t++)r[t]^=piv[i][t];
  }return true;
 }
};
int tid[N][N][N];
bool parity(const V& L){
 GF g;
 for(int e:L){
  if(pc(e)<3)continue;
  int i=bit(e),j=bit(e^(1<<i)),out=((1<<N)-1)^e,h=bit(out);
  for(int aa=e;aa;aa&=aa-1){int a=bit(aa);
   for(int bb=aa&(aa-1);bb;bb&=bb-1){
    int b=bit(bb);if(a==i&&b==j)continue;
    int uh=tid[i][j][h],vh=tid[a][b][h];
    for(int xx=out^(1<<h);xx;xx&=xx-1){
     int x=bit(xx),u=tid[i][j][x],v=tid[a][b][x];Row r{};
     r[0]=(uh<0)^(vh<0)^(u<0)^(v<0);
     for(int t:{abs(uh),abs(vh),abs(u),abs(v)})r[t/64]^=1ULL<<(t%64);
     if(!g.add(r))return false;
    }
   }
  }
 }return true;
}
void finish(){
 int eq=0;
 for(auto [r,b]:stab){
  bool same=true;
  for(unsigned k=0;k<v.size();k++){
   int h=A.g[r].pt[v[B.g[b].inv[k]]];
   if(h<v[k])return;
   if(h>v[k]){same=false;break;}
  }eq+=same;
 }
 assert(eq);total++;long long mult=A.g.size()*B.g.size()/eq;labeled+=mult;
 V L;for(unsigned i=0;i<A.l.size();i++)L.push_back(A.l[i]|(1<<(A.n+w[i])));
 for(unsigned i=0;i<B.l.size();i++)L.push_back((B.l[i]<<A.n)|(1<<v[i]));
 for(int e:A.f)L.push_back((1<<16)|e);
 for(int e:B.f)L.push_back((1<<16)|(e<<A.n));
 sort(L.begin(),L.end(),[](int a,int b){return pc(a)!=pc(b)?pc(a)>pc(b):a<b;});
 if(!parity(L))return;
 weak++;weaklab+=mult;uint64_t h=1469598103934665603ULL;
 for(int e:L)h=(h^(unsigned)e)*1099511628211ULL;
 if(representative.empty()||h<bestHash){representative=L;bestHash=h;}
}
void blue(int todo,int seen){
 if(!todo){if(seen==A.mask)finish();return;}
 int bestD=0,bestK=-1,all=seen,low=11;
 for(int jj=todo;jj;jj&=jj-1){
  int k=bit(jj),dom=allow[k];
  for(int ii=dom;ii;ii&=ii-1){int i=bit(ii);if(held[i]&B.l[k])dom^=1<<i;}
  if(!dom)return;all|=dom;
  if(pc(dom)<low){bestD=dom;bestK=k;low=pc(dom);}
 }
 if(all!=A.mask||pc(A.mask^seen)>pc(todo))return;
 for(int ii=bestD;ii;ii&=ii-1){int i=bit(ii);v[bestK]=i;held[i]^=B.l[bestK];
  blue(todo^(1<<bestK),seen|(1<<i));held[i]^=B.l[bestK];
 }
}
void red(int k,int seen,const V& fix){
 if(pc(B.mask^seen)>(int)w.size()-k)return;
 if(k==(int)w.size()){
  for(unsigned t=0;t<B.l.size();t++){
   int m=A.mask;for(int e=B.l[t];e;e&=e-1)m&=~occ[bit(e)];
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
 for(int j=0;j<B.n;j++){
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
 // Positive control: actual points (i,i*i mod 11,1), i=0,...,16.
 V control;for(int i=0;i<N;i++)for(int j=0;j<i;j++){
  int m=0;for(int k=0;k<N;k++)
   if((j-i)*(k*k%11-i*i%11)==(k-i)*(j*j%11-i*i%11))m|=1<<k;
  if(pc(m)>=3)control.push_back(m);
 }
 sort(control.begin(),control.end());control.erase(unique(control.begin(),control.end()),control.end());
 assert(!control.empty()&&parity(control));
 int id;while(cin>>id){
  A=readsk();B=readsk();assert(A.n+B.n==16);w.assign(A.l.size(),0);v.assign(B.l.size(),0);
  occ.assign(B.n,0);cap.assign(B.n,A.n);for(int e:B.l)for(int j=0;j<B.n;j++)cap[j]-=e>>j&1;
  allow.assign(v.size(),0);held.assign(A.n,0);V fix;for(unsigned j=0;j<B.g.size();j++)fix.push_back(j);
  representative.clear();orbitA=total=labeled=weak=weaklab=0;red(0,0,fix);
  cout<<id<<" "<<orbitA<<" "<<total<<" "<<labeled<<" "<<weak<<" "<<weaklab<<" :";
  for(int e:representative)cout<<" "<<e;cout<<endl;
 }
}
'''
args=[f"{h} {skeleton(7,i)} {skeleton(9,j)}" for h,(i,j,_) in enumerate(pairs)]
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"p.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","p.cpp","-o","p"],cwd=td,check=True)
    start=time.monotonic()
    try:
        out=subprocess.run([str(path/"p")],input="\n".join(args),capture_output=True,text=True,timeout=252,check=True).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout.decode() if isinstance(e.stdout,bytes) else (e.stdout or "")
        print("partial enumeration")
sums=Counter()
for line in out.splitlines():
    hdr,rep=line.split(":")
    idx,partial,tot,lab,w,wl=map(int,hdr.split())
    print(idx,"red orbits / full orbits / labeled within fixed skeletons / parity orbits / parity labeled:",partial,tot,lab,w,wl)
    sums.update(dict(complete_pairs=1,orbits=tot,labeled=lab,parity_pass=w,parity_pass_labeled=wl))
    if rep.strip():print("parity-surviving cover",rep)
print("totals",dict(sums),"elapsed",round(time.monotonic()-start,2))
```
