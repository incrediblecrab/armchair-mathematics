```python
from itertools import combinations, permutations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pathlib import Path
import tempfile, subprocess, shutil
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
D = Path(tempfile.mkdtemp(prefix="joint_root5_", dir=".")).resolve()
print("artifacts", D, flush=True)

# Check the solver's text stream directly, without materializing a Python
# list of proof lines. Deletions can discard any previously verified clause.
src = r'''
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <unordered_map>
#include <cstdint>
using namespace std;
struct Scan {
 FILE *f; int c;
 Scan(const char *s):f(fopen(s,"rb")){if(!f)exit(2);c=getc_unlocked(f);}
 void adv(){c=getc_unlocked(f);}
 void ws(){while(c!=EOF&&c<=32)adv();}
 int num(){ws();int sign=1,n=0;if(c=='-'){sign=-1;adv();}
  if(c<'0'||c>'9')exit(3);
  while(c>='0'&&c<='9'){n=n*10+c-'0';adv();}return sign*n;}
};
struct Row {vector<int> v; bool live;};
struct DB {
 int n; vector<Row> rows; vector<vector<int>> w;
 vector<signed char> val; vector<int> trail; size_t head=0; bool bad=false;
 unordered_multimap<uint64_t,int> ids;
 DB(int n):n(n),w(2*n+2),val(n+1){}
 int ix(int a){return 2*abs(a)+(a<0);}
 int value(int a){return a>0?val[a]:-val[-a];}
 bool put(int a){if(value(a))return value(a)>0;
  val[abs(a)]=a>0?1:-1;trail.push_back(a);return true;}
 bool bcp(){
  while(head<trail.size()){
   int f=-trail[head++];auto &ls=w[ix(f)];size_t p=0;
   while(p<ls.size()){
    int id=ls[p];auto &r=rows[id];
    if(!r.live){ls[p]=ls.back();ls.pop_back();continue;}
    auto &v=r.v;if(v[0]==f)swap(v[0],v[1]);
    if(v[1]!=f)abort();
    if(value(v[0])>0){++p;continue;}
    size_t k=2;while(k<v.size()&&value(v[k])<0)++k;
    if(k<v.size()){swap(v[1],v[k]);w[ix(v[1])].push_back(id);
      ls[p]=ls.back();ls.pop_back();}
    else {if(!put(v[0]))return false;++p;}
   }
  }return true;
 }
 uint64_t hashkey(const vector<int>&v){
  uint64_t h=1469598103934665603ULL;
  for(int x:v)h=(h^(uint32_t)x)*1099511628211ULL;
  return h;
 }
 void insert(vector<int> v){
  sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
  for(int x:v)if(binary_search(v.begin(),v.end(),-x))return;
  int id=rows.size();ids.emplace(hashkey(v),id);
  for(unsigned i=0;i<2&&i<v.size();++i){
   unsigned best=i;for(unsigned j=i+1;j<v.size();++j)
    if(value(v[j])>value(v[best]))best=j;
   swap(v[i],v[best]);
  }
  rows.push_back({move(v),true});auto &c=rows.back().v;
  if(c.size()>1){w[ix(c[0])].push_back(id);w[ix(c[1])].push_back(id);}
  if(bad)return;
  if(c.empty()||value(c[0])<0){bad=true;return;}
  if(c.size()==1||value(c[1])<0)if(!put(c[0])||!bcp())bad=true;
 }
 void del(vector<int> v){
  sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
  auto it=ids.find(hashkey(v));
  if(it!=ids.end()){rows[it->second].live=false;ids.erase(it);}
 }
 bool rup(const vector<int>&v){
  if(bad)return true;
  size_t lim=trail.size();bool ok=true;
  for(int x:v)if(!put(-x)){ok=false;break;}
  if(ok)ok=bcp();
  while(trail.size()>lim){val[abs(trail.back())]=0;trail.pop_back();}
  head=lim;return !ok;
 }
};
int main(int argc,char**argv){
 Scan f(argv[1]),p(argv[2]);int n=f.num(),m=f.num();DB d(n);
 long long count=0;
 for(int i=0;i<m;i++){vector<int>v;int x;while((x=f.num())){
  if(abs(x)>n)return 4;v.push_back(x);}d.insert(move(v));}
 for(;;){p.ws();if(p.c==EOF)break;
  bool del=p.c=='d';if(del)p.adv();vector<int>v;int x;
  while((x=p.num())){if(abs(x)>n)return 5;v.push_back(x);}
  if(del){d.del(move(v));continue;}
  if(!d.rup(v)){fprintf(stderr,"non-RUP at %lld\n",count+1);return 6;}
  ++count;if(v.empty()){printf("verified %lld RUP additions to empty\n",count);return 0;}
  d.insert(move(v));
 }
 if(!d.bad)return 7;printf("verified %lld RUP additions plus implicit empty\n",count);
}
'''
cc = shutil.which("c++") or shutil.which("g++")
if cc:
    (D/"checker.cpp").write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(D/"checker.cpp"),"-o",str(D/"check")],check=True)

def verify(S,F,n,tag):
    proof=D/(tag+".drup")
    cnf=D/(tag+".clauses")
    with cnf.open("w") as f:
        print(n,len(F),file=f)
        for c in F: f.write(" ".join(map(str,c))+" 0\n")
    stream=getattr(S.solver,"prfile",None)
    with proof.open("wb") as f:
        if stream is None:
            for line in S.get_proof(): f.write((line+"\n").encode())
        else:
            stream.seek(0)
            shutil.copyfileobj(stream,f,1<<20)
    if cc:
        subprocess.run([str(D/"check"),str(cnf),str(proof)],check=True)
    else:
        with Solver(name='m22') as Q, proof.open("rb") as f:
            bad=any(not Q.add_clause(c,no_return=False) for c in F)
            count=0
            for line in f:
                if line.startswith(b'd'): continue
                c=list(map(int,line.split()))
                assert c.pop()==0
                if not bad:
                    assert not Q.propagate(assumptions=[-x for x in c])[0]
                    bad=not Q.add_clause(c,no_return=False)
                count+=1
                if not c: break
            assert bad
            print("verified RUP additions",count,flush=True)
    with proof.open("rb") as f:
        import hashlib
        print(tag,"proof SHA-256",hashlib.file_digest(f,"sha256").hexdigest(),flush=True)

def solve(S,t):
    alarm=Timer(max(.1,t),S.interrupt)
    alarm.daemon=True; alarm.start()
    try: return S.solve_limited(expect_interrupt=True)
    finally: alarm.cancel(); alarm.join()

class Core:
    def __init__(self,n,capdeg):
        self.n=n; self.pool=IDPool()
        self.E={p:self.pool.id() for p in combinations(range(n),2)}
        self.F=[[-self.e(a,b),-self.e(b,c),-self.e(a,c)] for a,b,c in combinations(range(n),3)]
        for a in range(n):
            self.cap([self.e(a,b) for b in range(n) if b!=a],capdeg)
    def e(self,a,b): return self.E[min(a,b),max(a,b)]
    def add(self,*xs):
        if not any(x is True for x in xs): self.F.append([x for x in xs if x is not False])
    def cap(self,xs,k):
        k-=sum(x is True for x in xs)
        xs=[x for x in xs if type(x) is not bool]
        if k<0: self.F.append([])
        elif k<len(xs):
            self.F.extend(CardEnc.atmost(xs,k,vpool=self.pool,encoding=EncType.seqcounter).clauses)
    def step(self,skip,e,tail):
        z=self.pool.id(); add=self.add
        add(neg(skip),z); add(e,neg(tail),z)
        add(-z,skip,-e); add(-z,skip,tail)
        return z
    @lru_cache(None)
    def inner(self,h,i,j,k):
        if j-i+1<k: return False
        if k==1: return True
        z=self.step(self.inner(h,i+h,j-1+h,k),self.e(i,j),
                    self.inner(1-h,i+1-h,j-h,k-1))
        self.add(-z,self.inner(h,i,j,k-1))
        return z
    @lru_cache(None)
    def outer(self,h,i,j,t):
        if t==0: return True
        a,b=(self.n-1-j,i) if h==0 else (i,self.n-1-j)
        if a<(t+1)//2 or b<t//2: return False
        u,v=(i,j+1) if h==0 else (i-1,j)
        return self.step(self.outer(h,u,v,t),self.e(u,v),self.outer(1-h,u,v,t-1))
def neg(x): return not x if type(x) is bool else -x

ordered={2:3,3:5,4:8,5:10,6:13,7:15}
# Prove the missing ordered seed bound in a compressed instance.
C=Core(18,7)
for i,j in C.E:
    C.add(neg(C.inner(0,i,j,8)))
    for k in range(2,min(7,j-i+1)+1):
        # Prepending t outer steps flips orientation t times.
        h=(8-k)%2
        C.add(neg(C.inner(h,i,j,k)),neg(C.outer(h,i,j,8-k)))
for k,m in ordered.items():
    for j in range(m-1,18):
        for h in (0,1):
            spans=[(i,j) if h==0 else (17-j,17-i) for i in range(j-k+2)]
            C.cap([neg(C.inner(h,a,b,k)) for a,b in spans],m-k)
            if h==(8-k)%2: C.cap([C.outer(h,a,b,8-k) for a,b in spans],m-k)
with Solver(name='g4',bootstrap_with=C.F,with_proof=True) as S:
    ans=solve(S,23)
    print("ordered P8 on K18",ans,S.accum_stats()['conflicts'],flush=True)
    if ans is False:
        verify(S,C.F,C.pool.top,"seed8")
        ordered[8]=18

C=Core(20,8)
e,add,inner,outer=C.e,C.add,C.inner,C.outer
for i,j in C.E:
    for h in (0,1):
        add(neg(inner(h,i,j,9)))
        for k in range(2,min(8,j-i+1)+1):
            add(neg(inner(h,i,j,k)),neg(outer(h,i,j,9-k)))
for k,m in ordered.items():
    for j in range(m-1,20):
        for h in (0,1):
            spans=[(i,j) if h==0 else (19-j,19-i) for i in range(j-k+2)]
            C.cap([neg(inner(h,a,b,k)) for a,b in spans],m-k)
            C.cap([outer(h,a,b,9-k) for a,b in spans],m-k)

# For ordered seeds, all possible starts cannot be blue neighbors of
# two adjacent viable exterior landings. A single viable landing also
# forces all actual seed starts to form a red clique.
for k,m in ordered.items():
    for i in range(21-m):
        for j in range(i+m-1,20):
            for h in (0,1):
                side=range(j+1,20) if h==0 else range(i)
                viable={v:(outer(1,i,v,8-k) if h==0 else outer(0,v,j,8-k)) for v in side}
                viable={v:x for v,x in viable.items() if x is not False}
                for a,b in combinations(viable,2):
                    add(-e(a,b),neg(viable[a]),neg(viable[b]))
                if not viable: continue
                z=C.pool.id()
                for x in viable.values(): add(neg(x),z)
                starts=range(i,j-k+2) if h==0 else range(i+k-1,j+1)
                for a,b in combinations(starts,2):
                    s=inner(0,a,j,k) if h==0 else inner(1,i,a,k)
                    t=inner(0,b,j,k) if h==0 else inner(1,i,b,k)
                    add(-z,-e(a,b),neg(s),neg(t))

for k,m in ((3,5),(4,7),(5,10),(6,12),(7,15),(8,17)):
    for i in range(21-m):
        for j in range(i+m-1,20):
            prev=[True]+[False]*m
            for v in range(i,j+1):
                cur=prev.copy()
                for r in range(max(1,m-(j-v)),min(m,v-i+1)+1):
                    tests=[prev[r-1]]
                    if r<=m-k+1: tests.append(outer(0,v,j,9-k))
                    if r>=k: tests.append(outer(1,i,v,9-k))
                    if any(x is False for x in tests): continue
                    tests=[x for x in tests if x is not True]
                    if r==m: add(*(neg(x) for x in tests))
                    elif prev[r] is False and len(tests)<=1:
                        cur[r]=tests[0] if tests else True
                    elif prev[r] is not True:
                        z=C.pool.id();add(neg(prev[r]),z);add(*(neg(x) for x in tests),z)
                        cur[r]=z
                prev=cur

for a,b in C.E:
    row=[]
    for v in range(20):
        if v in (a,b): continue
        z=C.pool.id(); add(-z,e(a,v)); add(-z,e(b,v)); row.append(z)
    add(e(a,b),*row)

patterns=[(0,)+p for p in permutations(range(1,5)) if p[0]<p[-1]]
cycles=[{tuple(sorted((p[i-1],p[i]))) for i in range(5)} for p in patterns]
# Pattern 0 was excluded unconditionally in turn 7, hence at both ends.
for t in combinations(range(1,20),4):
    t=(0,)+t
    for v in (t,tuple(19-x for x in t)):
        add(*[-e(v[a],v[b]) for a,b in sorted(cycles[0])])

# One shared formula and proof for all remaining placements and patterns.
# Turn 5 certified that some end has a pattern <8. Reflect that end to 0.
X={r:{v:C.pool.id() for v in range(r,r+16)} for r in range(1,5)}
for r,row in X.items():
    add(*row.values())
    for x,y in combinations(row.values(),2): add(-x,-y)
    if r>1:
        for a,x in X[r-1].items():
            for b,y in row.items():
                if a>=b: add(-x,-y)
T={p:C.pool.id() for p in combinations(range(5),2)}
for (r,s),lit in T.items():
    for a in (X[r] if r else [0]):
        for b in X[s]:
            if a>=b: continue
            prefix=([-X[r][a]] if r else [])+[-X[s][b]]
            add(*prefix,-lit,e(a,b)); add(*prefix,lit,-e(a,b))
sel={c:C.pool.id() for c in range(1,8)}
add(*sel.values())
for c,z in sel.items():
    for p,l in T.items(): add(-z,l if p in cycles[c] else -l)

def recount(model):
    blue={p for p,z in C.E.items() if z in model}
    red=[0,0]; ns=nt=tri=0
    for s in combinations(range(20),9):
        ns+=1
        for h,t in enumerate((s,s[::-1])):
            p=(t[0],t[8],t[1],t[7],t[2],t[6],t[3],t[5],t[4])
            red[h]+=all(tuple(sorted(uv)) not in blue for uv in zip(p,p[1:]))
    for a,b,c in combinations(range(20),3):
        nt+=1; tri+=((a,b) in blue and (b,c) in blue and (a,c) in blue)
    print("BLUE",sorted(blue),"nine-subsets/triples/direct/reflected/triangles",
          ns,nt,*red,tri,flush=True)
    assert (ns,nt,*red,tri)==(167960,1140,0,0,0)

print("joint formula",C.pool.top,len(C.F),"seed bounds",ordered,flush=True)
with Solver(name='g4',bootstrap_with=C.F,with_proof=True) as S:
    ans=solve(S,min(140,224-(monotonic()-start)))
    print("joint patterns 1..7",ans,S.accum_stats(),round(monotonic()-start,2),flush=True)
    if ans is True: recount(set(S.get_model()))
    if ans is False: verify(S,C.F,C.pool.top,"joint")
```
