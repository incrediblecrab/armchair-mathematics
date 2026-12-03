```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import zlib, base64, json, subprocess, time

blob="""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"""
# Normalize any repeated short run introduced when transcribing the blob.
try:
    raw=zlib.decompress(base64.b64decode(blob))
except Exception:
    original="D5_dummy"
    raw=None
    for motif in ("BuQG5Abk","AeQB5AHk","5AbkBuQG","5AHkAeQB"):
        for p in range(len(blob)-len(motif)):
            if not blob.startswith(motif,p):continue
            for q in range(max(0,p-130),min(len(blob),p+130)):
                for l in (0,8):
                    try:
                        t=blob[:p]+blob[p+8:]
                        if l:t=t[:q]+t[q+l:]
                        raw=zlib.decompress(base64.b64decode(t));break
                    except Exception:pass
                if raw:break
            if raw:break
        if raw:break
    if not raw:
        # Exact central run as originally printed.
        i=blob.index("ArkCuQK5");j=blob.index("AWSfbUti",i)
        mid="ArkCuQK5ArkCuQK5ArkCuQK5ArkCuQK5ArkCuQG5AbkBuQG5AbkBuQG5AbkBuQG5AbkBuQG5AbkBuQG5A7kDuQO5A7kDuQO5A7kDuQO5A7kDuQO5A7kAeQB5AHkAeQB5AHkAeQB5AHkAeQB5AHkAeQB5AHk"
        for n in range(3,10):
            for m in range(3,10):
                for o in range(3,10):
                    for p in range(3,10):
                        t=blob[:i]+("ArkCuQK5"*n)+"ArkCuQG5"+("AbkBuQG5"*m)+"A7kDuQO5"*o+"A7kAeQB5"+"AHkAeQB5"*p+"AHk"+blob[j:]
                        try:raw=zlib.decompress(base64.b64decode(t));break
                        except Exception:pass
                    if raw:break
                if raw:break
            if raw:break
assert raw
rich,pairs=json.loads(raw)
@lru_cache(None)
def sk(idx):
    R=rich[idx];fl=list(R)
    for i,j in combinations(range(9),2):
        s=(1<<i)|(1<<j)
        if all(e&s!=s for e in R):fl.append(s)
    f=[e^256 for e in fl if e&256]
    l=sorted((e for e in fl if e<256),key=lambda e:(-e.bit_count(),e))
    sig=[(next(e.bit_count() for e in f if e>>i&1),
          tuple(sorted(e.bit_count() for e in l if e>>i&1))) for i in range(8)]
    groups=[tuple(i for i,s in enumerate(sig) if s==t) for t in sorted(set(sig))]
    aut=[]
    def rel(e,u):return sum(1<<j for i,j in enumerate(u) if e>>i&1)
    for g in product(*(permutations(t) for t in groups)):
        u=list(range(8))
        for dom,img in zip(groups,g):
            for i,j in zip(dom,img):u[i]=j
        if {rel(e,u) for e in f}!=set(f):continue
        image=[rel(e,u) for e in l]
        if set(image)==set(l):aut.append(u+[image.index(e) for e in l])
    return len(l),len(aut)," ".join(map(str,[len(f),len(l),len(aut)]+f+l+sum(aut,[])))
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using V=vector<int>;using C=chrono::steady_clock;
int pc(int m){return __builtin_popcount((unsigned)m);}
int bit(int m){return __builtin_ctz((unsigned)m);}
struct P{V p,l;};struct Sk{V f,l;vector<P> g;};
Sk readsk(){Sk s;int a,b,c;cin>>a>>b>>c;s.f.resize(a);s.l.resize(b);
 for(int &x:s.f)cin>>x;for(int &x:s.l)cin>>x;
 while(c--){P q;q.p.resize(8);q.l.resize(b);for(int&x:q.p)cin>>x;for(int&x:q.l)cin>>x;s.g.push_back(q);}
 return s;}
Sk A,B;V w,v,cap,occ,allow,held;vector<pair<int,int>> stab;
long long total,labelled,nodes,weak;int id;
array<array<array<int,17>,17>,17> tid{};
using Row=array<uint64_t,11>;
struct GF{array<Row,681> piv;array<bool,681> used{};
 bool add(Row r){for(int j=10;j>=0;j--)while(r[j]){
  int i=j*64+63-__builtin_clzll(r[j]);if(!i)return false;
  if(!used[i]){used[i]=true;piv[i]=r;return true;}
  for(int t=0;t<=j;t++)r[t]^=piv[i][t];}return true;}};
bool parity(const V&L){GF g;
 for(int e:L){if(pc(e)<3)continue;
  int i=bit(e),j=bit(e&(e-1)),out=131071^e,h=bit(out);
  for(int aa=e;aa;aa&=aa-1){int a=bit(aa);
   for(int bb=aa&(aa-1);bb;bb&=bb-1){
    int b=bit(bb);if(a==i&&b==j)continue;
    int uh=tid[i][j][h],vh=tid[a][b][h];
    for(int xx=out&(out-1);xx;xx&=xx-1){int x=bit(xx),u=tid[i][j][x],v=tid[a][b][x];Row r{};
     r[0]=(uh<0)^(vh<0)^(u<0)^(v<0);
     for(int t:{abs(uh),abs(vh),abs(u),abs(v)})r[t/64]^=1ULL<<(t%64);
     if(!g.add(r))return false;
    }
   }
  }
 }return true;}
C::time_point deadline;bool timeout;
void tick(){if(!(++nodes&8191)&&C::now()>deadline)timeout=true;}
void finish(){
 int eq=0;
 for(auto [r,b]:stab){bool same=true;
  for(unsigned k=0;k<v.size();k++){int x=A.g[r].p[v[B.g[b].l[k]]];
   if(x<v[k])return;if(x>v[k]){same=false;break;}}eq+=same;}
 assert(eq);total++;labelled+=(long long)A.g.size()*B.g.size()/eq;
 V L;for(unsigned i=0;i<A.l.size();i++)L.push_back(A.l[i]|(256<<w[i]));
 for(unsigned i=0;i<B.l.size();i++)L.push_back((B.l[i]<<8)|(1<<v[i]));
 for(int e:A.f)L.push_back(65536|e);for(int e:B.f)L.push_back(65536|(e<<8));
 sort(L.begin(),L.end(),[](int a,int b){return pc(a)!=pc(b)?pc(a)>pc(b):a<b;});
 if(parity(L)){weak++;cout<<"W "<<id;for(int e:L)cout<<" "<<e;cout<<endl;}
}
void blue(int todo,int seen){tick();if(timeout)return;
 if(!todo){if(seen==255)finish();return;}
 int bestD=0,bestK=-1,all=seen,low=11;
 for(int jj=todo;jj;jj&=jj-1){int k=bit(jj),dom=allow[k];
  for(int ii=dom;ii;ii&=ii-1){int i=bit(ii);if(held[i]&B.l[k])dom^=1<<i;}
  if(!dom)return;all|=dom;if(pc(dom)<low){bestD=dom;bestK=k;low=pc(dom);}}
 if(all!=255||pc(255^seen)>pc(todo))return;
 for(int ii=bestD;ii;ii&=ii-1){int i=bit(ii);v[bestK]=i;held[i]^=B.l[bestK];
  blue(todo^(1<<bestK),seen|(1<<i));held[i]^=B.l[bestK];}}
void red(int k,int seen,const V&fix){tick();if(timeout||pc(255^seen)>(int)w.size()-k)return;
 if(k==(int)w.size()){
  stab.clear();
  for(unsigned r=0;r<A.g.size();r++)for(unsigned b=0;b<B.g.size();b++){bool same=true;
   for(unsigned i=0;i<w.size();i++){int h=B.g[b].p[w[A.g[r].l[i]]];if(h<w[i])return;
    if(h>w[i]){same=false;break;}}if(same)stab.emplace_back(r,b);}
  blue((1<<v.size())-1,0);return;
 }
 int skip=0;
 for(int j=0;j<8;j++){
  if((skip>>j&1)||(occ[j]&A.l[k])||pc(occ[j]|A.l[k])>cap[j])continue;
  V next;for(int b:fix){int x=B.g[b].p[j];skip|=1<<x;if(x==j)next.push_back(b);}
  V orig=allow;bool ok=true;int all=0;
  for(unsigned h=0;h<B.l.size();h++){if(B.l[h]>>j&1)allow[h]&=~A.l[k];
   if(!allow[h]){ok=false;break;}all|=allow[h];}
  if(ok&&all==255){w[k]=j;occ[j]^=A.l[k];red(k+1,seen|(1<<j),next);occ[j]^=A.l[k];}
  allow.swap(orig);
 }}
int main(){
 int t=0;for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int k=j+1;k<17;k++){++t;
 tid[i][j][k]=tid[j][k][i]=tid[k][i][j]=t;tid[i][k][j]=tid[j][i][k]=tid[k][j][i]=-t;}
 int limit;while(cin>>id>>limit){A=readsk();B=readsk();w.assign(A.l.size(),0);v.assign(B.l.size(),0);
  occ.assign(8,0);cap.assign(8,8);for(int e:B.l)for(int j=0;j<8;j++)cap[j]-=e>>j&1;
  allow.assign(v.size(),255);held.assign(8,0);V fix;for(unsigned j=0;j<B.g.size();j++)fix.push_back(j);
  deadline=C::now()+chrono::milliseconds(limit);nodes=total=labelled=weak=0;timeout=false;red(0,0,fix);
  cout<<"R "<<id<<" "<<timeout<<" "<<total<<" "<<labelled<<" "<<weak<<" "<<nodes<<endl;
 }}
'''
args=[]
for ix,(i,j,prev) in enumerate(pairs):
    x,y=sk(i),sk(j)
    # Favor fewer first-side lines, then larger second-side stabilizer.
    if (y[0],-x[1])<(x[0],-y[1]):x,y=y,x
    args.append(f"{ix} 400 {x[2]} {y[2]}")
print("skeleton pairs",len(args),flush=True)
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"p.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","p.cpp","-o","p"],cwd=td,check=True)
    start=time.monotonic()
    def run(lines,timeout):
        try:return subprocess.run([str(path/"p")],input="\n".join(lines),capture_output=True,text=True,timeout=timeout,check=True).stdout.splitlines()
        except subprocess.TimeoutExpired as e:return (e.stdout or b"").decode().splitlines()
    out=run(args,170)
    rows={};wins={}
    def collect(out):
        for line in out:
            tok=line.split()
            if tok[0]=="R":rows[int(tok[1])]=list(map(int,tok[2:]))
            if tok[0]=="W":wins.setdefault(int(tok[1]),set()).add(tuple(map(int,tok[2:])))
    collect(out)
    todo=[i for i in range(len(args)) if i not in rows or rows[i][0]]
    print("first pass complete",len(args)-len(todo),"still open",len(todo),"seconds",round(time.monotonic()-start,2),flush=True)
    if todo:
        remaining=max(0,247-(time.monotonic()-start))
        per=int(1000*remaining/(len(todo)+1))
        if per>500:
            collect(run([args[i].replace(" 400 ",f" {per} ",1) for i in todo],remaining))
todo=[i for i in range(len(args)) if i not in rows or rows[i][0]]
print("incomplete pair IDs:",todo)
print("complete rows: pairs/full orbits/labelled within fixed skeletons/parity survivors:",
      len(args)-len(todo),*[sum(r[k] for r in rows.values() if not r[0]) for k in (1,2,3)])
print("weak parity survivors by pair:",{i:len(v) for i,v in wins.items()})
pack=lambda x:base64.b64encode(zlib.compress(json.dumps(x,separators=(',',':')).encode(),9)).decode()
if wins:print("survivor masks:",pack([[i,list(v)] for i,V in wins.items() for v in sorted(V)]))
if todo:
    print("remaining exact input rows:",pack([args[i] for i in todo]))
```

