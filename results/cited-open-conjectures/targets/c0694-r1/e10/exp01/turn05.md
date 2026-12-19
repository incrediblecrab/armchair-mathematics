```python
from array import array
from collections import Counter
import ctypes as ct
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import random, shutil, subprocess, tempfile, time
from pysat.solvers import Solver

start = time.monotonic()
V = tuple(range(16))
I = sum(i << (4*i) for i in V)
def delta(c):
    return sum((i ^ j) << (4*i) for i, j in zip(c, c[1:]+c[:1]))
q = I ^ delta((0,1,2,3)) ^ delta((4,5))
qm = [(q >> (4*i)) & 15 for i in V]
tab = bytes(qm[x & 15] | (qm[x >> 4] << 4) for x in range(256))
def Q(p):
    return int.from_bytes(p.to_bytes(8, "little").translate(tab), "little")
ed = [(sum(1 << x for x in e), delta(e)) for e in combinations(V, 2)]
four = {I ^ delta((a,)+o) for a,*s in combinations(V,4) for o in permutations(s)}
W0 = set(four)
for a,b,c in combinations(range(10),3):
    m = (1<<a)|(1<<b)|(1<<c)
    for n,e in ed:
        if not (m & n):
            W0.update((I^delta((a,b,c))^e, I^delta((a,c,b))^e))
for j,(m,e) in enumerate(ed):
    for k in range(j+1,len(ed)):
        n,f = ed[k]
        if m & n: continue
        for z,g in ed[k+1:]:
            if not ((m|n)&z) and (m<1024)+(n<1024)+(z<1024)>=2:
                W0.add(I^e^f^g)
Wq = set(map(Q,W0))
W, shared, F = W0|Wq, W0&Wq, four|set(map(Q,four))
assert len(W)==128778
rows = sorted(W)
random.Random(44949).shuffle(rows)
def order(r):
    x = (r^I)>>40
    return (r not in shared, ((x|x>>1|x>>2|x>>3)&0x111111).bit_count(), r not in F)
rows.sort(key=order)

# Each local SAT instance frees a neighborhood of old centers around a hole.
# Cover clauses protect every required row any freed center owned. Binary
# exclusions cover collisions everywhere, not merely on those required rows.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Map{
 vector<U> key;vector<int> val;unsigned mask;
 Map(int b):key(1u<<b),val(key.size()),mask(key.size()-1){}
 unsigned home(U x)const{x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return (x^(x>>31))&mask;}
 unsigned slot(U x)const{auto k=home(x);while(key[k]&&key[k]!=x)k=(k+1)&mask;return k;}
 int get(U x)const{return val[slot(x)];}
 void put(U x,int v){auto k=slot(x);if(key[k])abort();key[k]=x;val[k]=v;}
 void del(U x){auto k=slot(x);if(!key[k])abort();for(auto j=(k+1)&mask;key[j];j=(j+1)&mask){
 auto h=home(key[j]);if(((j-h)&mask)>=((j-k)&mask)){key[k]=key[j];val[k]=val[j];k=j;}}
 key[k]=0;val[k]=0;}
};
Map win(19),own(23);
vector<U>w;
vector<int>who,mark,zone,need,cl,old;
vector<U>cand,cert;
int epoch=0,H,A[120],B[120],removed=0,inserted=0;
struct Center{U p;vector<int> hits;bool live;};
vector<Center>C(1);
U sw(U p,int t){U x=((p>>A[t])^(p>>B[t]))&15;return p^(x<<A[t])^(x<<B[t]);}
void add(U p){
 int id=C.size();C.push_back({p,{},true});
 for(int t=0;t<120;t++){
  U r=sw(p,t);own.put(r,id);
  if(int x=win.get(r)){if(who[x-1])abort();who[x-1]=id;C[id].hits.push_back(x-1);--H;}
 }
}
void drop(int id){
 if(id<=2||!C[id].live)abort();C[id].live=false;
 for(int t=0;t<120;t++)own.del(sw(C[id].p,t));
 for(int r:C[id].hits){if(who[r]!=id)abort();who[r]=0;++H;}
}
U state=44949;
U rand64(){state^=state<<13;state^=state>>7;state^=state<<17;return state;}
mt19937 gen(160005);
extern "C" int init(U *rows,int n,U p,U q){
 w.assign(rows,rows+n);who.resize(n);H=n;
 int h=0;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){A[h]=4*i;B[h++]=4*j;}
 for(int i=0;i<n;i++)win.put(w[i],i+1);
 add(p);add(q);array<int,120>ord;for(int i=0;i<120;i++)ord[i]=i;
 for(int i=0;i<n;i++)if(!who[i]){
  int best=-1,good=0;U chosen=0;
  for(int j=0;j<120;j++){int k=j+rand64()%(120-j);swap(ord[k],ord[j]);U c=sw(w[i],ord[j]);int t=0;
   for(;t<120&&!own.get(sw(c,t));t++);if(t<120)continue;
   int score=0;for(t=0;t<120;t++)score+=bool(win.get(sw(c,t)));
   if(score>best){best=score;chosen=c;}if(++good==24)break;
  }if(chosen)add(chosen);
 }
 if(C.size()!=43929||H!=1881)abort();return H;
}
extern "C" int holes(){return H;}
extern "C" int covered(int r){return who[r]!=0;}
struct Opt{array<int,24>b;int k=0,score=0;unsigned tie;};
void expand(int r,int width,int cap,int maxNew){
 if((int)zone.size()>=cap)return;
 vector<Opt> opts;
 for(int j=0;j<120;j++){
  U p=sw(w[r],j);
  if(who[r] && p==C[who[r]].p)continue;
  Opt x{};int t=0;
  for(;t<120;t++){
   int v=own.get(sw(p,t));if(!v)continue;
   if(v<=2)break;
   if(mark[v]==epoch||find(x.b.begin(),x.b.begin()+x.k,v)!=x.b.begin()+x.k)continue;
   if(x.k==maxNew)break;x.b[x.k++]=v;x.score+=1+C[v].hits.size();
  }
  if(t==120){x.tie=gen();opts.push_back(x);}
 }
 sort(opts.begin(),opts.end(),[](auto&x,auto&y){return x.score==y.score?x.tie<y.tie:x.score<y.score;});
 int take=0;
 for(auto&x:opts){
  if((int)zone.size()+x.k>cap)continue;
  for(int i=0;i<x.k;i++){int v=x.b[i];if(mark[v]!=epoch){mark[v]=epoch;zone.push_back(v);}}
  if(++take==width)break;
 }
}
extern "C" int instance(int root,int cap,int fan,int follow){
 if(who[root])abort();
 ++epoch;mark.resize(C.size());zone.clear();need.clear();cl.clear();cand.clear();old.clear();
 expand(root,fan,cap,18);
 for(int j=0;j<(int)zone.size() && (int)zone.size()<cap && follow;j++){
  const auto& hits=C[zone[j]].hits;
  for(int r:hits){expand(r,follow,cap,5);if((int)zone.size()>=cap)break;}
 }
 need.push_back(root);
 for(int v:zone)need.insert(need.end(),C[v].hits.begin(),C[v].hits.end());
 unordered_map<U,int> known;known.reserve(need.size()*4+10);
 for(int r:need){
  bool possible=false;
  for(int j=0;j<120;j++){
   U p=sw(w[r],j);auto it=known.find(p);int id;
   if(it!=known.end())id=it->second;
   else{
    int t=0;
    for(;t<120;t++){
     int v=own.get(sw(p,t));if(v && mark[v]!=epoch)break;
    }
    if(t!=120)continue;
    int v=own.get(sw(p,0));id=cand.size()+1;cand.push_back(p);
    old.push_back(v && C[v].p==p?v:0);known.emplace(p,id);
   }
   possible=true;cl.push_back(id);
  }
  if(!possible)return -1;
  cl.push_back(0);
 }
 for(int i=0;i<(int)cand.size();i++)for(int j=0;j<i;j++){
  U x=cand[i]^cand[j];x=(x|x>>1|x>>2|x>>3)&0x1111111111111111ULL;
  if(__builtin_popcountll(x)<=4){cl.push_back(-i-1);cl.push_back(-j-1);cl.push_back(0);}
 }
 return cl.size();
}
extern "C" int* clauses(){return cl.data();}
extern "C" int nvars(){return cand.size();}
extern "C" int* prev(){return old.data();}
extern "C" int apply(int root,unsigned char* active){
 int before=H;vector<unsigned char>keep(C.size());
 for(int i=0;i<(int)cand.size();i++)if(active[i]&&old[i])keep[old[i]]=1;
 for(int v:zone)if(!keep[v]){drop(v);++removed;}
 for(int i=0;i<(int)cand.size();i++)if(active[i]&&!old[i]){add(cand[i]);++inserted;}
 for(int r:need)if(!who[r])abort();
 if(!who[root]||H>=before)abort();return H;
}
extern "C" int dels(){return removed;}
extern "C" int ins(){return inserted;}
extern "C" int verify(){
 vector<U>prod;cert.clear();for(auto&c:C)if(c.live){
  cert.push_back(c.p);for(int j=0;j<120;j++)prod.push_back(sw(c.p,j));
 }
 sort(cert.begin(),cert.end());sort(prod.begin(),prod.end());
 if(adjacent_find(prod.begin(),prod.end())!=prod.end())abort();
 int miss=0;for(auto u:w)miss+=!binary_search(prod.begin(),prod.end(),u);
 if(miss!=H||!C[1].live||!C[2].live)abort();return cert.size();
}
extern "C" U* certificate(){return cert.data();}
'''
with tempfile.TemporaryDirectory(prefix="zone16-", dir=".") as name:
    lib = Path(name).resolve()/"repair.so"
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-","-O3","-march=native",
                    "-std=c++17","-shared","-fPIC","-o",str(lib)],
                   input=src,text=True,check=True,timeout=40)
    s = ct.CDLL(str(lib))
    U = ct.c_uint64
    s.init.argtypes = [ct.POINTER(U),ct.c_int,U,U]
    s.clauses.restype = s.prev.restype = ct.POINTER(ct.c_int)
    s.certificate.restype = ct.POINTER(U)
    s.apply.argtypes = [ct.c_int,ct.POINTER(ct.c_ubyte)]
    print("regenerated patch holes:", s.init((U*len(rows))(*rows),len(rows),I,q), flush=True)
    pending = [i for i in range(len(rows)) if not s.covered(i)]
    rng = random.Random(160005)
    for cap,fan,follow,conf in [(20,7,0,500),(45,12,2,800),(85,15,3,2000),
                                (150,24,4,5000),(310,32,5,10000),(550,50,6,18000),
                                (850,80,7,24000)]:
        rng.shuffle(pending)
        stats = Counter()
        before = s.holes()
        for r in pending:
            if time.monotonic()-start > 268: break
            if s.covered(r): continue
            n = s.instance(r,cap,fan,follow)
            if n < 0:
                stats["empty clause"] += 1
                continue
            nv = s.nvars()
            data = s.clauses()[:n]
            clauses, k = [], 0
            while k<n:
                end = data.index(0,k)
                clauses.append(data[k:end])
                k=end+1
            old = s.prev()[:nv]
            with Solver(name="m22",bootstrap_with=clauses) as sol:
                sol.set_phases([i+1 if v else -i-1 for i,v in enumerate(old)])
                sol.conf_budget(conf)
                ok = sol.solve_limited()
                if ok:
                    active = (ct.c_ubyte*nv)()
                    for lit in sol.get_model():
                        if lit>0: active[lit-1]=1
                    s.apply(r,active)
            stats[{True:"SAT",False:"UNSAT",None:"capped"}[ok]] += 1
        pending = [r for r in pending if not s.covered(r)]
        assert len(pending)==s.holes()
        print("zone cap,fan,follow", (cap,fan,follow), dict(stats), "holes",before,"->",len(pending),
              "elapsed",round(time.monotonic()-start,1), flush=True)
        if not pending or time.monotonic()-start>268: break
    count = s.verify()
    raw = ct.string_at(s.certificate(),8*count)
    print("independent product enumeration:", count,"centers;",120*count,"distinct products;",
          len(W)-len(pending),"window rows hit;",len(pending),"holes")
    print("committed deletions/insertions:",s.dels(),s.ins(),
          "sorted packed centers SHA256:",sha256(raw).hexdigest())
    print("remaining hole examples:", [f"{rows[r]:016x}" for r in sorted(pending)[:12]])
```
