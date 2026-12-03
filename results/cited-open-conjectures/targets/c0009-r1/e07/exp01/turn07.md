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
D = Path(tempfile.mkdtemp(prefix="root5_proof_", dir="."))
print("artifacts", D.resolve(), flush=True)

# Independent forward RUP checker. Keep root consequences, backtrack all
# assumptions after each addition, and honor proof deletions when present.
cpp = r'''
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Clause { vector<int> v; bool live; };
struct DB {
    vector<Clause> C;
    vector<vector<int>> watch;
    vector<signed char> val;
    vector<int> trail;
    map<vector<int>,vector<int>> bykey;
    size_t prop=0;
    bool inconsistent=false;
    DB(int n):watch(2*n+2),val(n+1,0){}
    int idx(int x){return 2*abs(x)+(x<0);}
    int value(int x){return x>0?val[x]:-val[-x];}
    bool put(int x){
        if(value(x)) return value(x)>0;
        val[abs(x)]=x>0?1:-1; trail.push_back(x); return true;
    }
    bool bcp(){
        while(prop<trail.size()){
            int f=-trail[prop++];
            auto &w=watch[idx(f)];
            size_t i=0;
            while(i<w.size()){
                int id=w[i]; auto &c=C[id];
                if(!c.live){w[i]=w.back(); w.pop_back();continue;}
                auto &v=c.v;
                if(v[0]==f) swap(v[0],v[1]);
                if(v[1]!=f) abort();
                if(value(v[0])>0){++i;continue;}
                size_t k=2;
                while(k<v.size() && value(v[k])<0) ++k;
                if(k<v.size()){
                    swap(v[1],v[k]); watch[idx(v[1])].push_back(id);
                    w[i]=w.back(); w.pop_back();
                } else {
                    if(!put(v[0])) return false;
                    ++i;
                }
            }
        }
        return true;
    }
    void insert(vector<int> v){
        sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end());
        for(int x:v) if(binary_search(v.begin(),v.end(),-x)) return;
        int id=C.size(); bykey[v].push_back(id);
        // Watch true literals first, then unassigned, then false.
        for(int i=0;i<2 && i<(int)v.size();++i){
            int best=i;
            for(int j=i+1;j<(int)v.size();++j)
                if(value(v[j])>value(v[best])) best=j;
            swap(v[i],v[best]);
        }
        C.push_back({move(v),true}); auto &u=C.back().v;
        if(u.size()>=2){
            watch[idx(u[0])].push_back(id); watch[idx(u[1])].push_back(id);
        }
        if(inconsistent) return;
        if(u.empty() || value(u[0])<0){inconsistent=true;return;}
        if(u.size()==1 || value(u[1])<0)
            if(!put(u[0]) || !bcp()) inconsistent=true;
    }
    void del(vector<int> v){
        sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end());
        auto it=bykey.find(v);
        if(it!=bykey.end() && !it->second.empty()){
            int id=it->second.back(); it->second.pop_back(); C[id].live=false;
        }
    }
    bool rup(const vector<int>& v){
        if(inconsistent) return true;
        size_t lim=trail.size();
        bool ok=true;
        for(int x:v) if(!put(-x)){ok=false;break;}
        if(ok) ok=bcp();
        while(trail.size()>lim){val[abs(trail.back())]=0;trail.pop_back();}
        prop=lim;
        return !ok;
    }
};
int main(int argc,char** argv){
    if(argc!=3) return 1;
    ifstream f(argv[1]),p(argv[2]);
    string a,b;int n,m;
    if(!(f>>a>>b>>n>>m) || a!="p" || b!="cnf") return 2;
    DB db(n);
    auto read=[&](istream& in,vector<int>& v){
        int x;
        while(in>>x){
            if(!x) return true;
            if(x < -n || x > n) return false;
            v.push_back(x);
        }
        return false;
    };
    for(int i=0;i<m;++i){vector<int> v;if(!read(f,v)) return 3;db.insert(move(v));}
    long long cnt=0; string line;
    while(getline(p,line)){
        istringstream in(line); in>>ws;
        if(in.peek()==EOF) continue;
        bool del=in.peek()=='d'; if(del) in.get();
        vector<int> v; if(!read(in,v)) return 4;
        if(del){db.del(move(v));continue;}
        if(!db.rup(v)){cerr<<"non-RUP addition "<<cnt+1<<endl;return 5;}
        ++cnt;
        if(v.empty()){cout<<"verified RUP additions "<<cnt<<endl;return 0;}
        db.insert(move(v));
    }
    if(!db.inconsistent){cerr<<"no final conflict"<<endl;return 6;}
    cout<<"verified RUP additions "<<cnt<<" plus implicit empty"<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++")
if cc:
    (D/"check.cpp").write_text(cpp)
    subprocess.run([cc,"-std=c++17","-O3",str(D/"check.cpp"),"-o",str(D/"check")],
                   check=True)

V = range(20)
pairs = list(combinations(V,2))
pool = IDPool()
E = {p:pool.id() for p in pairs}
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
for a in V: cap([e(a,b) for b in V if a!=b],8)

def step(skip,edge,tail):
    z=pool.id()
    add(neg(skip),z); add(edge,neg(tail),z)
    add(-z,skip,-edge); add(-z,skip,tail)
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

# robust(h,i,j,t) is forced if two blue-adjacent first landings
# outside [i,j] each admit t-1 more outward steps using only exterior
# vertices. Every possible interior start is red to one of this pair.
@lru_cache(None)
def robust(h,i,j,t):
    side=list(range(j+1,20)) if h==0 else list(range(i-1,-1,-1))
    if len(side)<2: return False
    v=side[0]
    def tail(x):
        return outer(1,i,x,t-1) if h==0 else outer(0,x,j,t-1)
    candidates=[x for x in side[1:] if tail(x) is not False]
    skip=robust(h,i if h==0 else v,v if h==0 else j,t)
    if tail(v) is False or not candidates: return skip
    z=pool.id()
    add(neg(skip),z)
    for x in candidates:
        add(-e(v,x),neg(tail(v)),neg(tail(x)),z)
    return z

# Ordered seed upper bounds below were independently RUP-verified on
# turn 6 (order 2 is immediate). Do not use the unverified order-8 bound.
ordered={2:3,3:5,4:8,5:10,6:13,7:15}
reflect={2:3,3:5,4:7,5:10,6:12,7:15,8:17}
for i,j in pairs:
    for h in (0,1):
        add(neg(inner(h,i,j,9)))
        for k in range(2,min(8,j-i+1)+1):
            t=9-k
            add(neg(inner(h,i,j,k)),neg(outer(h,i,j,t)))
    for k in range(1,min(8,j-i+1)+1):
        t=9-k
        r=[robust(h,i,j,t) for h in (0,1)]
        for h in (0,1):
            # Extend a seed starting at either an endpoint or an interior vertex.
            for v in (range(i,j-k+2) if h==0 else range(i+k-1,j+1)):
                seed=inner(0,v,j,k) if h==0 else inner(1,i,v,k)
                add(neg(r[h]),neg(seed))
            if j-i+1>=ordered.get(k,1 if k==1 else 21):
                add(neg(r[h]))
        if j-i+1>=reflect.get(k,1):
            add(neg(r[0]),neg(r[1]))

for k,m in ordered.items():
    for j in range(m-1,20):
        for h in (0,1):
            intervals=[(i,j) if h==0 else (19-j,19-i) for i in range(j-k+2)]
            cap([outer(h,a,b,9-k) for a,b in intervals],m-k)
            cap([neg(inner(h,a,b,k)) for a,b in intervals],m-k)

for k,m in reflect.items():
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

for a,b in pairs:
    row=[]
    for v in V:
        if v in (a,b): continue
        z=pool.id()
        F.extend([[-z,e(a,v)],[-z,e(b,v)]])
        row.append(z)
    F.append([e(a,b)]+row)

patterns=[(0,)+p for p in permutations(range(1,5)) if p[0]<p[-1]]
cycles=[{tuple(sorted((p[i-1],p[i]))) for i in range(5)} for p in patterns]
X={r:{v:pool.id() for v in range(r,r+16)} for r in range(1,5)}
for r,row in X.items():
    F.append(list(row.values()))
    F.extend([[-x,-y] for x,y in combinations(row.values(),2)])
    if r>1:
        F.extend([[-x,-y] for a,x in X[r-1].items() for b,y in row.items() if a>=b])
print("common variables/clauses",pool.top,len(F),flush=True)

def formula(c,cert):
    A=F.copy()
    for r,s in combinations(range(5),2):
        sign=1 if (r,s) in cycles[c] else -1
        for a in (X[r] if r else [0]):
            for b in X[s]:
                if a<b:
                    A.append(([-X[r][a]] if r else [])+[-X[s][b],sign*e(a,b)])
    # Only use exclusions already verified in this run. Host reflection
    # permits each such exclusion at the opposite end as well.
    for q in cert:
        for tail in combinations(range(1,20),4):
            t=(0,)+tail
            for s in (t,tuple(19-x for x in t)):
                A.append([-e(s[a],s[b]) for a,b in sorted(cycles[q])])
    return A

def check(c,A,proof):
    cnf=D/f"{c}.cnf"; trace=D/f"{c}.drup"
    with cnf.open("w") as f:
        print("p cnf",pool.top,len(A),file=f)
        for row in A: print(*row,0,file=f)
    sha=sha256()
    with trace.open("wb") as f:
        for line in proof:
            raw=(line+"\n").encode()
            sha.update(raw); f.write(raw)
    if cc:
        subprocess.run([str((D/"check").resolve()),str(cnf),str(trace)],check=True)
    else:
        with Solver(name='m22') as Q:
            bad=any(not Q.add_clause(row,no_return=False) for row in A)
            n=0
            for line in proof:
                if line.startswith('d'): continue
                row=list(map(int,line.split()))
                assert row.pop()==0
                if not bad:
                    assert not Q.propagate(assumptions=[-x for x in row])[0]
                    bad=not Q.add_clause(row,no_return=False)
                n+=1
                if not row: break
            assert bad
            print("verified RUP additions",n,flush=True)
    print("verified pattern",c,"proof SHA-256",sha.hexdigest(),flush=True)

def recount(model):
    blue={p for p in pairs if E[p] in model}
    red=[0,0]; ns=nt=tri=0
    for s in combinations(V,9):
        ns+=1
        for h,t in enumerate((s,s[::-1])):
            p=(t[0],t[8],t[1],t[7],t[2],t[6],t[3],t[5],t[4])
            red[h]+=all(tuple(sorted(uv)) not in blue for uv in zip(p,p[1:]))
    for a,b,c in combinations(V,3):
        nt+=1; tri+=((a,b) in blue and (b,c) in blue and (a,c) in blue)
    print("BLUE",sorted(blue),"nine-subsets/triples/direct/reflected/triangles",
          ns,nt,*red,tri,flush=True)
    assert (ns,nt,*red,tri)==(167960,1140,0,0,0)

cert=[]
for c in (0,1,3,5,2,4,6,7,8,9,10,11):
    remaining=270-(monotonic()-start)
    if remaining<30: break
    A=formula(c,cert)
    with Solver(name='g4',bootstrap_with=A,with_proof=True) as S:
        alarm=Timer(min(75,remaining-24),S.interrupt)
        alarm.daemon=True; alarm.start()
        try: ans=S.solve_limited(expect_interrupt=True)
        finally: alarm.cancel(); alarm.join()
        print("root pattern",c,patterns[c],"prior exclusions",cert,
              "result",ans,"conflicts",S.accum_stats()['conflicts'],flush=True)
        if ans is True:
            recount(set(S.get_model())); break
        if ans is False:
            check(c,A,S.get_proof()); cert.append(c)
print("certified rooted pattern exclusions",cert,flush=True)
```
