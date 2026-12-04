```python
from itertools import combinations as comb, permutations
from collections import Counter
import ctypes as ct
from pathlib import Path
import tempfile, subprocess, shutil, random, time, hashlib
from pysat.solvers import Solver

begin = time.monotonic()
V = tuple(range(16))
I = sum(i << (4*i) for i in V)
def d(c):
    return sum((i ^ j) << (4*i) for i,j in zip(c,c[1:]+c[:1]))
q = I ^ d((0,1,2,3)) ^ d((4,5))
qm = [(q >> (4*i)) & 15 for i in V]
tab = bytes(qm[x&15] | (qm[x>>4]<<4) for x in range(256))
def Q(p):
    return int.from_bytes(p.to_bytes(8,"little").translate(tab),"little")
edges = [(sum(1<<i for i in e),d(e)) for e in comb(V,2)]
four = {I ^ d((a,)+o) for a,*s in comb(V,4) for o in permutations(s)}
W0 = set(four)
S0 = set(four)
for a,b,c in comb(V,3):
    m = (1<<a)|(1<<b)|(1<<c)
    triples = [I ^ d((a,b,c)), I ^ d((a,c,b))]
    for n,e in edges:
        if not (m&n):
            v = [p^e for p in triples]
            S0.update(v)
            if c<10: W0.update(v)
for j,(m,e) in enumerate(edges):
    for k in range(j+1,len(edges)):
        n,f = edges[k]
        if m&n: continue
        for z,g in edges[k+1:]:
            if (m|n)&z: continue
            r = I^e^f^g
            S0.add(r)
            if (m<1024)+(n<1024)+(z<1024)>=2: W0.add(r)
Wq = set(map(Q,W0))
W, shared, F = W0|Wq, W0&Wq, four|set(map(Q,four))
Sq = set(map(Q,S0))
shell, sharedS = S0|Sq, S0&Sq
assert (len(W),len(shell))==(128778,435402)
def exterior(r):
    x = (r^I)>>40
    return ((x|x>>1|x>>2|x>>3)&0x111111).bit_count()
rows = sorted(W)
random.Random(44949).shuffle(rows)
rows.sort(key=lambda r:(r not in shared, exterior(r), r not in F))
extension = sorted(shell-W)
random.Random(160006).shuffle(extension)
extension.sort(key=lambda r:(r not in sharedS,exterior(r)))
del S0,Sq,W0,Wq

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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
 void clear(){vector<U>().swap(key);vector<int>().swap(val);}
};
Map win(19),own(23);
vector<U>w,cand,cert;
vector<int>who,mark,zone,need,cl,old;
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
int greedy(int from,int samples,double seconds){
 using clock=chrono::steady_clock;auto start=clock::now();
 array<int,120>ord;for(int i=0;i<120;i++)ord[i]=i;
 int i=from;
 for(;i<(int)w.size();i++){
  if((i%256)==0 && chrono::duration<double>(clock::now()-start).count()>seconds)break;
  if(who[i])continue;
  int best=-1,good=0;U chosen=0;
  for(int j=0;j<120;j++){int k=j+rand64()%(120-j);swap(ord[k],ord[j]);U c=sw(w[i],ord[j]);int t=0;
   for(;t<120&&!own.get(sw(c,t));t++);if(t<120)continue;
   int score=0;for(t=0;t<120;t++)score+=bool(win.get(sw(c,t)));
   if(score>best){best=score;chosen=c;}if(++good==samples)break;
  }if(chosen)add(chosen);
 }
 return i-from;
}
extern "C" int init(U *rows,int n,U p,U q){
 w.assign(rows,rows+n);who.resize(n);H=n;
 int h=0;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){A[h]=4*i;B[h++]=4*j;}
 for(int i=0;i<n;i++)win.put(w[i],i+1);
 add(p);add(q);if(greedy(0,24,150)!=n||C.size()!=43929||H!=1881)abort();return H;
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
 int take=0;for(auto&x:opts){
  if((int)zone.size()+x.k>cap)continue;
  for(int i=0;i<x.k;i++){int v=x.b[i];if(mark[v]!=epoch){mark[v]=epoch;zone.push_back(v);}}
  if(++take==width)break;
 }
}
extern "C" int instance(int *roots,int nr,int cap,int fan,int follow){
 ++epoch;mark.resize(C.size());zone.clear();need.clear();cl.clear();cand.clear();old.clear();
 for(int h=0;h<nr;h++){int r=roots[h];if(who[r])abort();expand(r,fan,cap,18);need.push_back(r);}
 for(int j=0;j<(int)zone.size() && (int)zone.size()<cap && follow;j++){
  for(int r:C[zone[j]].hits){expand(r,follow,cap,5);if((int)zone.size()>=cap)break;}
 }
 for(int v:zone)need.insert(need.end(),C[v].hits.begin(),C[v].hits.end());
 unordered_map<U,int> known;known.reserve(need.size()*4+10);
 for(int r:need){
  bool possible=false;
  for(int j=0;j<120;j++){
   U p=sw(w[r],j);auto it=known.find(p);int id;
   if(it!=known.end())id=it->second;
   else{
    int t=0;for(;t<120;t++){int v=own.get(sw(p,t));if(v && mark[v]!=epoch)break;}
    if(t!=120)continue;
    int v=own.get(sw(p,0));id=cand.size()+1;cand.push_back(p);
    old.push_back(v && C[v].p==p?v:0);known.emplace(p,id);
   }
   possible=true;cl.push_back(id);
  }
  if(!possible)return -1;cl.push_back(0);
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
extern "C" int apply(unsigned char* active){
 int before=H;vector<unsigned char>keep(C.size());
 for(int i=0;i<(int)cand.size();i++)if(active[i]&&old[i])keep[old[i]]=1;
 for(int v:zone)if(!keep[v]){drop(v);++removed;}
 for(int i=0;i<(int)cand.size();i++)if(active[i]&&!old[i]){add(cand[i]);++inserted;}
 for(int r:need)if(!who[r])abort();
 if(H>=before)abort();return H;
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
extern "C" int extend(U* extra,int n,int seconds){
 int from=w.size();w.insert(w.end(),extra,extra+n);
 win.clear();own.clear();win=Map(20);own=Map(25);
 for(int i=0;i<(int)w.size();i++)win.put(w[i],i+1);
 who.assign(w.size(),0);H=w.size();
 for(int i=1;i<(int)C.size();i++)if(C[i].live){
  C[i].hits.clear();for(int j=0;j<120;j++){U u=sw(C[i].p,j);own.put(u,i);
   if(int v=win.get(u)){who[v-1]=i;C[i].hits.push_back(v-1);--H;}
  }
 }
 printf("full shell before extension: %d covered, %d holes\n",int(w.size())-H,H);fflush(stdout);
 return greedy(from,12,seconds);
}
'''
with tempfile.TemporaryDirectory(prefix="joint16-",dir=".") as name:
    lib = Path(name).resolve()/"run.so"
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-","-O3","-march=native",
                    "-std=c++17","-shared","-fPIC","-o",str(lib)],input=src,text=True,check=True,timeout=40)
    s = ct.CDLL(str(lib))
    U, J = ct.c_uint64, ct.c_int
    s.init.argtypes = [ct.POINTER(U),J,U,U]
    s.instance.argtypes = [ct.POINTER(J),J,J,J,J]
    s.clauses.restype = s.prev.restype = ct.POINTER(J)
    s.certificate.restype = ct.POINTER(U)
    s.apply.argtypes = [ct.POINTER(ct.c_ubyte)]
    s.extend.argtypes = [ct.POINTER(U),J,J]
    assert s.init((U*len(rows))(*rows),len(rows),I,q)==1881
    pending = [i for i in range(len(rows)) if not s.covered(i)]
    rng = random.Random(160005)
    def attempt(roots,cap,fan,follow,conf):
        n = s.instance((J*len(roots))(*roots),len(roots),cap,fan,follow)
        if n<0: return "empty"
        nv = s.nvars()
        data = s.clauses()[:n]
        old = s.prev()[:nv]
        def clauses():
            k=0
            while k<n:
                end=data.index(0,k)
                yield data[k:end]
                k=end+1
        with Solver(name="m22",bootstrap_with=clauses()) as sol:
            sol.set_phases([i+1 if v else -i-1 for i,v in enumerate(old)])
            sol.conf_budget(conf)
            ok = sol.solve_limited()
            if ok:
                active = (ct.c_ubyte*nv)()
                for lit in sol.get_model():
                    if lit>0: active[lit-1]=1
                s.apply(active)
        return {True:"SAT",False:"UNSAT",None:"capped"}[ok]
    def certificate(label,total):
        count = s.verify()
        raw = ct.string_at(s.certificate(),8*count)
        print(label,"centers",count,"distinct products",120*count,"required covered",total-s.holes(),
              "holes",s.holes(),"sorted <u8 SHA256",hashlib.sha256(raw).hexdigest(),flush=True)
    passes = [(20,7,0,500),(45,12,2,800),(85,15,3,2000),(150,24,4,5000),
              (310,32,5,10000),(550,50,6,18000),(850,80,7,24000),
              (1250,85,8,40000),(1600,110,8,55000),(2100,55,5,70000),
              (2600,100,6,80000),(3200,75,5,80000)]
    for i,(cap,fan,follow,conf) in enumerate(passes):
        rng.shuffle(pending)
        stats=Counter()
        if 7<=i and 1<len(pending)<=4:
            stats["joint "+attempt(pending,cap,fan,follow,conf)] += 1
        for r in pending:
            if time.monotonic()-begin>235: break
            if not s.covered(r): stats[attempt([r],cap,fan,follow,conf)]+=1
        pending=[r for r in pending if not s.covered(r)]
        assert len(pending)==s.holes()
        print("zone",cap,dict(stats),"remaining",len(pending),"elapsed",round(time.monotonic()-begin,1),flush=True)
        if not pending or time.monotonic()-begin>235: break
    certificate("WINDOW",len(W))
    print("committed deletions/insertions:",s.dels(),s.ins(),
          "remaining rows:",[f"{rows[r]:016x}" for r in pending[:20]],flush=True)
    if not pending:
        n = s.extend((U*len(extension))(*extension),len(extension),max(1,int(265-(time.monotonic()-begin))))
        print("additional ordered rows processed:",n,"of",len(extension),flush=True)
        certificate("FULL TWO-ROOT SHELL ATTEMPT",len(shell))
```
