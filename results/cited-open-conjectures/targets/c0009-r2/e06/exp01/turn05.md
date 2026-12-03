```python
from itertools import combinations, pairwise
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from threading import Timer
import gzip, hashlib, shutil, subprocess
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Glucose4

start = monotonic()
out = Path(mkdtemp(prefix="r84-check3-", dir=".")).resolve()
print("artifacts", out, flush=True)

# Native forward RUP replay: no SAT search or learned clauses of its own.
# Only already-checked clauses can enter the watch lists. A deletion can
# safely be ignored; even a hash collision can only remove a checked clause.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
struct W {int id,block;};
struct Checker {
    vector<signed char> val;
    vector<vector<W>> watch;
    vector<vector<int>> db;
    unordered_map<uint64_t,int> learned;
    vector<int> trail;
    size_t q=0;
    bool ok=true;
    Checker(int n): val(2*n+2),watch(2*n+2) {}
    bool put(int x) {
        if(val[x]) return val[x]>0;
        val[x]=1; val[x^1]=-1; trail.push_back(x); return true;
    }
    bool prop() {
        while(q<trail.size()){
            int x=trail[q++]^1;
            auto &ws=watch[x];
            for(size_t i=0;i<ws.size();){
                W w=ws[i];
                if(val[w.block]>0){++i;continue;}
                auto &c=db[w.id];
                if(c.empty()){ws[i]=ws.back();ws.pop_back();continue;}
                if(c[0]==x) swap(c[0],c[1]);
                if(c[1]!=x) abort();
                int y=c[0];
                if(val[y]>0){ws[i++].block=y;continue;}
                size_t k=2;
                while(k<c.size() && val[c[k]]<0) ++k;
                if(k<c.size()){
                    swap(c[1],c[k]);
                    watch[c[1]].push_back({w.id,y});
                    ws[i]=ws.back();ws.pop_back();
                } else {
                    ws[i++].block=y;
                    if(!put(y)) return false;
                }
            }
        }
        return true;
    }
    static uint64_t key(const vector<int>& a){
        uint64_t k=0;
        for(uint64_t x:a){
            x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
            x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
            k+=x^(x>>31);
        }
        return k;
    }
    void add(const vector<int>& a,bool record){
        if(!ok) return;
        vector<int> c; c.reserve(a.size());
        for(int x:a){
            if(val[x]>0) return;
            if(val[x]==0) c.push_back(x);
        }
        if(c.empty()){ok=false;return;}
        if(c.size()==1){ok=put(c[0]) && prop();return;}
        int id=db.size();
        watch[c[0]].push_back({id,c[1]});
        watch[c[1]].push_back({id,c[0]});
        db.push_back(std::move(c));
        if(record) learned[key(a)]=id;
    }
    void del(const vector<int>& a){
        auto it=learned.find(key(a));
        if(it!=learned.end()){
            vector<int>().swap(db[it->second]); learned.erase(it);
        }
    }
    bool rup(const vector<int>& a){
        if(!ok) return true;
        size_t saved=trail.size();
        bool consistent=true;
        for(int x:a) if(!put(x^1)){consistent=false;break;}
        if(consistent) consistent=prop();
        while(trail.size()>saved){
            int x=trail.back();trail.pop_back();val[x]=val[x^1]=0;
        }
        q=saved;
        return !consistent;
    }
};
static bool clause(FILE* f,int nv,vector<int>& a,bool& deletion){
    a.clear(); deletion=false;
    int c=getc_unlocked(f);
    while(c!=EOF && c<=32)c=getc_unlocked(f);
    if(c==EOF)return false;
    if(c=='d'){deletion=true;c=getc_unlocked(f);}
    while(true){
        while(c!=EOF && c<=32)c=getc_unlocked(f);
        int neg=(c=='-');
        if(neg)c=getc_unlocked(f);
        if(c<'0'||c>'9') abort();
        int n=0;
        while(c>='0'&&c<='9'){n=n*10+c-'0';c=getc_unlocked(f);}
        if(n==0)return true;
        if(n>nv)abort();
        a.push_back(2*n+neg);
    }
}
int main(int argc,char** argv){
    if(argc!=3)return 1;
    FILE *f=fopen(argv[1],"rb"),*p=fopen(argv[2],"rb");
    if(!f||!p)return 1;
    int nv,nc;
    if(fscanf(f,"p cnf %d %d",&nv,&nc)!=2)return 1;
    Checker ck(nv);vector<int>a;bool d;
    for(int i=0;i<nc;++i){
        if(!clause(f,nv,a,d)||d)return 1;
        ck.add(a,false);
    }
    long long n=0;
    while(clause(p,nv,a,d)){
        if(d){ck.del(a);continue;}
        ++n;
        if(!ck.rup(a)){
            fprintf(stderr,"non-RUP addition %lld\n",n);return 2;
        }
        if(a.empty()){
            printf("CHECKED empty clause; RUP additions %lld\n",n);return 0;
        }
        ck.add(a,true);
    }
    fprintf(stderr,"missing empty clause\n");return 3;
}
'''
(out/"rup.cpp").write_text(cpp)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "native compiler unavailable"
checker = str(out/"rup")
subprocess.run([cc,"-O3","-std=c++17",str(out/"rup.cpp"),"-o",checker],check=True)
# Reject a false empty clause; accept a genuine non-root RUP derivation.
(out/"test.cnf").write_text("p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
(out/"test.proof").write_text("0\n")
assert subprocess.run([checker,str(out/"test.cnf"),str(out/"test.proof")],
                      capture_output=True).returncode == 2
(out/"test.proof").write_text("1 0\n0\n")
assert subprocess.run([checker,str(out/"test.cnf"),str(out/"test.proof")],
                      capture_output=True).returncode == 0

V=range(24)
edges=list(combinations(V,2))
B={e:k for k,e in enumerate(edges,1)}
def edge(i,j): return B[min(i,j),max(i,j)]
walk=(0,10,1,9,4,8,6,7)
split=[edge(x,y) for x,y in pairwise(walk)]
prior=Path("/home/runner/work/_temp/w/r84t3-uhndswnu")

if (prior/"oriented.cnf").is_file():
    F=CNF(from_file=str(prior/"oriented.cnf"))
else:
    F=CNF(from_clauses=[[-edge(a,b),-edge(b,c),-edge(c,d),-edge(a,d)]
                         for a,b,c,d in combinations(V,4)])
    T={}
    for d in range(1,24):
        for i in range(24-d):
            j=i+d
            for s in (0,1):
                carry=(i,j-1) if s==0 else (i+1,j)
                inner=(i+1,j) if s==0 else (i,j-1)
                for h in range(2,min(7,d+1)+1):
                    t=T[s,i,j,h]=F.nv+1
                    c=T.get((s,*carry,h))
                    p=T.get((1-s,*inner,h-1))
                    e=B[i,j]
                    if c: F.append([-c,t])
                    if h==2: F.append([e,t])
                    else:
                        F.append([e,-p,t])
                        F.append([-t,T[s,i,j,h-1]])
                    alt=[c] if c else []
                    F.append([-t,*alt,-e])
                    if h>2: F.append([-t,*alt,p])
                if d>=7: F.append([B[i,j],-T[1-s,*inner,7]])
    arc={}
    for i,j in edges:
        e=B[i,j]
        f=F.nv+1
        g=f+1
        arc[i,j],arc[j,i]=f,g
        F.extend([[-f,e],[-g,e],[-e,f,g],[-f,-g]])
        if j==i+1: F.append([-g])
        if (i,j)==(0,23): F.append([-f])
    for a,b,c in combinations(V,3):
        tri=[-B[a,b],-B[b,c],-B[a,c]]
        for x,y in ((a,b),(b,c),(c,a)): F.append(tri+[arc[x,y]])
    for v in V:
        neighbors=[x for x in V if x!=v]
        for side in (0,1):
            group={x:(arc[v,x] if side==0 else arc[x,v]) for x in neighbors}
            for x,y in combinations(neighbors,2):
                F.append([-group[x],-group[y],-B[x,y]])
            F.extend(CardEnc.atmost(list(group.values()),bound=7,top_id=F.nv,
                                    encoding=EncType.seqcounter).clauses)
    orders=((0,7,1,6,2,5,3,4),(7,0,6,1,5,2,4,3))
    for lo in V:
        for hi in range(lo+7,min(24,lo+11)):
            for mid in combinations(range(lo+1,hi),6):
                vs=(lo,*mid,hi)
                for order in orders:
                    F.append([edge(vs[x],vs[y]) for x,y in pairwise(order)])
assert (F.nv,len(F.clauses))==(8866,56870)
units=[-split[0],-split[1],split[2]]
assert units==[-10,-32,31]
F.extend([[u] for u in units])
cnf,proof=out/"branch3.cnf",out/"branch3.drup"
F.to_file(str(cnf))
if (prior/"branch3.drup.gz").is_file():
    with gzip.open(prior/"branch3.drup.gz","rb") as src, proof.open("wb") as dst:
        shutil.copyfileobj(src,dst,1024*1024)
    print("recovered turn 3 proof",flush=True)
else:
    with Glucose4(bootstrap_with=F.clauses,with_proof=True) as sat:
        timer=Timer(165,sat.interrupt)
        timer.start()
        try: result=sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("branch 3",result,"conflicts",sat.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if result is None: raise SystemExit
        if result is True:
            pos={x for x in sat.get_model() if x>0}
            mask=sum(1<<k for k in range(276) if k+1 in pos)
            b=[[0]*24 for _ in V]
            for k,(i,j) in enumerate(edges): b[i][j]=b[j][i]=(mask>>k)&1
            dr=rf=cy=n8=n4=0
            for a,c,e,g,h,f,d,z in combinations(V,8):
                n8+=1
                dr+=not (b[a][z] or b[z][c] or b[c][d] or b[d][e] or b[e][f] or b[f][g] or b[g][h])
                rf+=not (b[z][a] or b[a][d] or b[d][c] or b[c][f] or b[f][e] or b[e][h] or b[h][g])
            for a,c,d,z in combinations(V,4):
                n4+=1
                cy+=b[a][c]*b[c][d]*b[d][z]*b[z][a]
            print("blue mask",hex(mask),"blue edges",mask.bit_count(),
                  "8-subsets/direct/reflected",n8,dr,rf,"4-subsets/perimeters",n4,cy,flush=True)
            assert all((u>0)==(abs(u) in pos) for u in units)
            assert (n8,dr,rf,n4,cy)==(735471,0,0,10626,0)
            (out/"witness.txt").write_text(hex(mask)+"\n")
            raise SystemExit
        sat.prfile.seek(0)
        with proof.open("wb") as dst:
            shutil.copyfileobj(sat.prfile,dst,1024*1024)
            dst.write(b"\n0\n")
print("retained raw bytes",proof.stat().st_size,"begin native replay",flush=True)
subprocess.run([checker,str(cnf),str(proof)],check=True)
with proof.open("rb") as f: digest=hashlib.file_digest(f,"sha256").hexdigest()
print("branch 3 CHECKED, raw trace SHA256",digest,"elapsed",round(monotonic()-start,2),flush=True)
```
