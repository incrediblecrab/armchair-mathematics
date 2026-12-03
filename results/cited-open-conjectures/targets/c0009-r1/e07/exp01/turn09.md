```python
from itertools import combinations, permutations
from functools import lru_cache
from threading import Timer
from pathlib import Path
from time import monotonic
import hashlib, shutil, subprocess, tempfile
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# One certificate for the union of ALL twelve patterns, with no prior
# rooted-pattern exclusion, no host reflection reduction, and no fixed gaps.
D = Path(tempfile.mkdtemp(prefix="all12_root5_", dir=".")).resolve()
V = range(20)
pool = IDPool()
E = {p:pool.id() for p in combinations(V,2)}
def e(a,b): return E[min(a,b),max(a,b)]
F = [[-e(a,b),-e(b,c),-e(a,c)] for a,b,c in combinations(V,3)]
def neg(x): return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
def cap(xs,n):
    n -= sum(x is True for x in xs)
    xs = [x for x in xs if type(x) is not bool]
    if n < 0: F.append([])
    elif n < len(xs):
        F.extend(CardEnc.atmost(xs,n,vpool=pool,encoding=EncType.seqcounter).clauses)
for v in V: cap([e(v,w) for w in V if w!=v],8)

def step(skip,blue,tail):
    z=pool.id()
    add(neg(skip),z); add(blue,neg(tail),z)
    add(-z,skip,-blue); add(-z,skip,tail)
    return z

@lru_cache(None)
def inner(h,i,j,k):
    if j-i+1<k: return False
    if k==1: return True
    z=step(inner(h,i+h,j-1+h,k),e(i,j),inner(1-h,i+1-h,j-h,k-1))
    add(-z,inner(h,i,j,k-1))
    return z

@lru_cache(None)
def outer(h,i,j,t):
    if t==0: return True
    a,b=(19-j,i) if h==0 else (i,19-j)
    if a<(t+1)//2 or b<t//2: return False
    u,v=(i,j+1) if h==0 else (i-1,j)
    return step(outer(h,u,v,t),e(u,v),outer(1-h,u,v,t-1))

for i,j in E:
    for h in (0,1):
        add(neg(inner(h,i,j,9)))
        for k in range(2,min(8,j-i+1)+1):
            add(neg(inner(h,i,j,k)),neg(outer(h,i,j,9-k)))

# These one-orientation seed upper bounds have checked proofs from
# turns 6 and 8. They apply separately to either orientation by reflection.
ordered={2:3,3:5,4:8,5:10,6:13,7:15,8:18}
for k,m in ordered.items():
    for j in range(m-1,20):
        for h in (0,1):
            spans=[(i,j) if h==0 else (19-j,19-i) for i in range(j-k+2)]
            cap([neg(inner(h,a,b,k)) for a,b in spans],m-k)
            cap([outer(h,a,b,9-k) for a,b in spans],m-k)
    for i in range(21-m):
        for j in range(i+m-1,20):
            for h in (0,1):
                side=range(j+1,20) if h==0 else range(i)
                viable={v:(outer(1,i,v,8-k) if h==0 else outer(0,v,j,8-k)) for v in side}
                viable={v:x for v,x in viable.items() if x is not False}
                if not viable: continue
                for a,b in combinations(viable,2):
                    add(-e(a,b),neg(viable[a]),neg(viable[b]))
                z=pool.id()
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
                        z=pool.id()
                        add(neg(prev[r]),z); add(*(neg(x) for x in tests),z)
                        cur[r]=z
                prev=cur

for a,b in E:
    row=[]
    for v in V:
        if v in (a,b): continue
        z=pool.id(); add(-z,e(a,v)); add(-z,e(b,v)); row.append(z)
    add(e(a,b),*row)

X={r:{v:pool.id() for v in range(r,r+16)} for r in range(1,5)}
for r,row in X.items():
    add(*row.values())
    for x,y in combinations(row.values(),2): add(-x,-y)
    if r>1:
        for a,x in X[r-1].items():
            for b,y in row.items():
                if a>=b: add(-x,-y)
T={p:pool.id() for p in combinations(range(5),2)}
for (r,s),lit in T.items():
    for a in (X[r] if r else [0]):
        for b in X[s]:
            if a>=b: continue
            prefix=([-X[r][a]] if r else [])+[-X[s][b]]
            add(*prefix,-lit,e(a,b)); add(*prefix,lit,-e(a,b))
patterns=[(0,)+p for p in permutations(range(1,5)) if p[0]<p[-1]]
cycles=[frozenset(tuple(sorted((p[i-1],p[i]))) for i in range(5)) for p in patterns]
assert len(set(cycles))==12
selectors=[pool.id() for _ in cycles]
add(*selectors)
for z,cycle in zip(selectors,cycles):
    for p,l in T.items(): add(-z,l if p in cycle else -l)
print("all 12 selectors",selectors,"variables",pool.top,"clauses",len(F),flush=True)

# Independent RUP checker with two watched literals. A deletion can safely
# discard even an arbitrary proved clause; retained root units are entailed.
cpp=r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
struct Input{
 FILE*f;int ch;Input(char*s):f(fopen(s,"rb")){if(!f)exit(2);next();}
 void next(){ch=getc_unlocked(f);}
 void ws(){while(ch!=EOF&&ch<=32)next();}
 int num(){ws();int a=0,sign=1;if(ch=='-'){sign=-1;next();}
 if(ch<'0'||ch>'9')exit(3);while(ch>='0'&&ch<='9'){a=10*a+ch-'0';next();}return sign*a;}
};
struct Row{vector<int>v;bool live;};
struct Watch{int id,block;};
struct DB{
 vector<Row>rows;vector<vector<Watch>>ws;vector<signed char>val;
 vector<int>trail;size_t head=0;bool bad=false;unordered_multimap<uint64_t,int> ids;
 DB(int n):ws(2*n+2),val(n+1){}
 int ix(int x){return 2*abs(x)+(x<0);}
 int value(int x){return x>0?val[x]:-val[-x];}
 bool put(int x){if(value(x))return value(x)>0;
 val[abs(x)]=x>0?1:-1;trail.push_back(x);return true;}
 bool bcp(){while(head<trail.size()){int f=-trail[head++];auto &ls=ws[ix(f)];
 for(size_t p=0;p<ls.size();){
 auto w=ls[p];if(value(w.block)>0){++p;continue;}
 auto &r=rows[w.id];if(!r.live){ls[p]=ls.back();ls.pop_back();continue;}
 auto&v=r.v;if(v[0]==f)swap(v[0],v[1]);if(v[1]!=f)abort();
 ls[p].block=v[0];if(value(v[0])>0){++p;continue;}
 size_t k=2;while(k<v.size()&&value(v[k])<0)++k;
 if(k<v.size()){swap(v[1],v[k]);ws[ix(v[1])].push_back({w.id,v[0]});
 ls[p]=ls.back();ls.pop_back();}else{if(!put(v[0]))return false;++p;}
 }}return true;}
 uint64_t key(const vector<int>&v){uint64_t h=1469598103934665603ULL;
 for(int x:v)h=(h^(uint32_t)x)*1099511628211ULL;return h;}
 void insert(vector<int>v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 for(int x:v)if(binary_search(v.begin(),v.end(),-x))return;
 int id=rows.size();ids.emplace(key(v),id);
 for(unsigned i=0;i<2&&i<v.size();++i){unsigned best=i;
 for(unsigned j=i+1;j<v.size();++j)if(value(v[j])>value(v[best]))best=j;swap(v[i],v[best]);}
 rows.push_back({move(v),true});auto &c=rows.back().v;
 if(c.size()>1){ws[ix(c[0])].push_back({id,c[1]});ws[ix(c[1])].push_back({id,c[0]});}
 if(bad)return;if(c.empty()||value(c[0])<0){bad=true;return;}
 if(c.size()==1||value(c[1])<0)if(!put(c[0])||!bcp())bad=true;}
 void del(vector<int>v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 auto it=ids.find(key(v));if(it!=ids.end()){rows[it->second].live=false;ids.erase(it);}}
 bool rup(const vector<int>&v){if(bad)return true;size_t lim=trail.size();bool ok=true;
 for(int x:v)if(!put(-x)){ok=false;break;}if(ok)ok=bcp();
 while(trail.size()>lim){val[abs(trail.back())]=0;trail.pop_back();}head=lim;return !ok;}
};
int main(int argc,char**argv){Input f(argv[1]),p(argv[2]);f.ws();if(f.ch!='p')return 2;
 f.next();f.ws();for(char c: {'c','n','f'}){if(f.ch!=c)return 2;f.next();}
 int n=f.num(),m=f.num();DB d(n);long long cnt=0;
 for(int i=0;i<m;i++){vector<int>v;int x;while((x=f.num())){if(abs(x)>n)return 3;v.push_back(x);}
 d.insert(move(v));}for(;;){p.ws();if(p.ch==EOF)return 7;bool del=p.ch=='d';if(del)p.next();
 vector<int>v;int x;while((x=p.num())){if(abs(x)>n)return 4;v.push_back(x);}
 if(del){d.del(move(v));continue;}if(!d.rup(v)){fprintf(stderr,"non-RUP at %lld\n",cnt+1);return 5;}
 ++cnt;if(v.empty()){printf("verified %lld RUP additions to the empty clause\n",cnt);return 0;}
 d.insert(move(v));}}
'''
(D/"checker.cpp").write_text(cpp)
cc=shutil.which("c++") or shutil.which("g++")
assert cc
subprocess.run([cc,"-std=c++17","-O3",str(D/"checker.cpp"),"-o",str(D/"check")],check=True)
cnf=D/"all12.cnf"; trace=D/"all12.drup"
with cnf.open("w") as f:
    print("p cnf",pool.top,len(F),file=f)
    for c in F: f.write(" ".join(map(str,c))+" 0\n")
def digest(p):
    with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
print("artifacts",D,"CNF SHA-256",digest(cnf),flush=True)

t=monotonic()
with Solver(name="g4",bootstrap_with=F,with_proof=True) as S:
    alarm=Timer(150,S.interrupt); alarm.daemon=True; alarm.start()
    try: ans=S.solve_limited(expect_interrupt=True)
    finally: alarm.cancel(); alarm.join()
    print("joint all twelve",ans,S.accum_stats(),"solve seconds",round(monotonic()-t,2),flush=True)
    if ans is True:
        model=set(S.get_model()); B={p for p,z in E.items() if z in model}
        red=[0,0]; ns=nt=tri=0
        for s in combinations(V,9):
            ns+=1
            for h in (0,1):
                t=list(s if not h else reversed(s))
                walk=[]
                while t:
                    walk.append(t.pop(0))
                    if t: walk.append(t.pop())
                red[h]+=all(tuple(sorted(uv)) not in B for uv in zip(walk,walk[1:]))
        for a,b,c in combinations(V,3):
            nt+=1; tri+=((a,b) in B and (a,c) in B and (b,c) in B)
        print("BLUE",sorted(B),"nine-subsets/triples/direct/reflected/triangles",ns,nt,*red,tri,flush=True)
        assert (ns,nt,*red,tri)==(167960,1140,0,0,0)
    if ans is False:
        with trace.open("wb") as f:
            s=getattr(S.solver,"prfile",None)
            if s is None:
                for line in S.get_proof(): f.write((line+"\n").encode())
            else:
                s.seek(0); shutil.copyfileobj(s,f,1<<20)
        print("proof SHA-256",digest(trace),flush=True)
        subprocess.run([str(D/"check"),str(cnf),str(trace)],check=True)
```
