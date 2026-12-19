```python
from itertools import combinations, pairwise
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from multiprocessing import get_context
import hashlib, shutil, subprocess
import pysolvers
from pysat import solvers
from pysat.formula import CNF

out = Path(mkdtemp(prefix="r84-lrat-", dir=".")).resolve()
print("artifacts", out, flush=True)

# Check explicit LRAT propagation hints instead of rediscovering each
# propagation by searching the full database. Fail closed on RAT hints.
checker_src = r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cctype>
using namespace std;
struct Reader {
    FILE *f;
    explicit Reader(const char *p): f(fopen(p,"rb")) {if(!f) abort();}
    int token(int &x){
        int c=getc_unlocked(f);
        while(c!=EOF && isspace(c)) c=getc_unlocked(f);
        if(c==EOF)return 0;
        if(c=='d')return 2;
        bool neg=c=='-';
        if(neg)c=getc_unlocked(f);
        if(c<'0'||c>'9')return -1;
        x=0;
        do{x=10*x+(c-'0'); c=getc_unlocked(f);}while(c>='0'&&c<='9');
        if(c!=EOF && !isspace(c))return -1;
        if(neg)x=-x;
        return 1;
    }
    int num(){int x;if(token(x)!=1)abort();return x;}
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    Reader cnf(argv[1]),p(argv[2]);
    int nv,nc;
    if(fscanf(cnf.f,"p cnf %d %d",&nv,&nc)!=2)return 1;
    vector<vector<int>> db(nc+1);
    vector<char> live(nc+1,1);
    for(int id=1;id<=nc;id++)
        for(int x;(x=cnf.num())!=0;)db[id].push_back(x);
    vector<int> stamp(nv+1),value(nv+1);
    int current=0;long long additions=0,hints=0;
    for(;;){
        int id,x;int kind=p.token(id);
        if(!kind){fprintf(stderr,"no verified empty clause\n");return 2;}
        if(kind!=1 || id<0)return 3;
        kind=p.token(x);
        if(kind==2){
            while((x=p.num())!=0){
                if(x<=0 || x>=(int)db.size())return 4;
                live[x]=0;vector<int>().swap(db[x]);
            }
            continue;
        }
        if(kind!=1 || id<=(int)db.size()-1)return 5;
        ++current;++additions;
        vector<int> c;bool conflict=false;
        auto put=[&](int lit){
            int v=abs(lit);
            if(v>=(int)stamp.size()){stamp.resize(v+1);value.resize(v+1);}
            if(stamp[v]==current){if(value[v]!=(lit>0))conflict=true;}
            else {stamp[v]=current;value[v]=(lit>0);}
        };
        while(x){c.push_back(x);put(-x);x=p.num();}
        while((x=p.num())!=0){
            if(x<0){fprintf(stderr,"RAT hint at %d\n",id);return 6;}
            if(x>=(int)db.size() || !live[x])return 7;
            ++hints;
            if(conflict)continue;
            int missing=0,unit=0;bool satisfied=false;
            for(int lit:db[x]){
                int v=abs(lit);
                if(v>=(int)stamp.size() || stamp[v]!=current){++missing;unit=lit;}
                else if(value[v]==(lit>0)){satisfied=true;break;}
            }
            if(!satisfied && missing==0)conflict=true;
            if(!satisfied && missing==1)put(unit);
        }
        if(!conflict){fprintf(stderr,"failed RUP at %d\n",id);return 8;}
        if(c.empty()){
            printf("CHECKED empty clause; %lld additions; %lld hints\n",additions,hints);
            return 0;
        }
        db.resize(id+1);live.resize(id+1);
        db[id].swap(c);live[id]=1;
    }
}
'''
(out/"check.cpp").write_text(checker_src)
cc = shutil.which("c++") or shutil.which("g++")
check = str(out/"check")
subprocess.run([cc,"-O3","-std=c++17",str(out/"check.cpp"),"-o",check],check=True)
tiny = CNF(from_clauses=[[1,2],[1,-2],[-1,2],[-1,-2]])
tiny.to_file(str(out/"tiny.cnf"))
(out/"bad.lrat").write_text("5 0 1 2 3 4 0\n")
assert subprocess.run([check,str(out/"tiny.cnf"),str(out/"bad.lrat")],
                      capture_output=True).returncode != 0

def prove(version, clauses, path):
    Cls = getattr(solvers,"Cadical"+version)
    with path.open("w+b") as trace:
        with Cls() as s:
            s.configure({"lrat":1,"binary":0,"factor":0})
            getattr(pysolvers,"cadical"+version+"_tracepr")(s.cadical,trace)
            s.append_formula(clauses)
            res=s.solve()
            model=s.get_model() if res else None
            stats=s.accum_stats()
    return res,model,stats

version=None
for v in ("195","300"):
    if not hasattr(solvers,"Cadical"+v) or not hasattr(pysolvers,"cadical"+v+"_tracepr"):
        continue
    path=out/("tiny"+v+".lrat")
    try:
        res,_,_=prove(v,tiny.clauses,path)
    except (AttributeError,RuntimeError,solvers.NoSuchSolverError) as err:
        print(v,str(err),flush=True)
        continue
    raw=path.read_bytes()
    print("solver",v,"tiny proof",repr(raw[:300]),flush=True)
    proc=subprocess.run([check,str(out/"tiny.cnf"),str(path)],capture_output=True)
    print("tiny replay",proc.returncode,proc.stdout,proc.stderr,flush=True)
    if res is False and proc.returncode==0:
        version=v
        break
if version is None:
    print("No validated native LRAT writer; no branch verdict in this run.",flush=True)
    raise SystemExit

V=range(24)
edges=list(combinations(V,2))
B={e:k for k,e in enumerate(edges,1)}
def edge(i,j): return B[min(i,j),max(i,j)]
F=CNF(from_clauses=[[-B[a,b],-B[b,c],-B[c,d],-B[a,d]]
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
                if h<=d: F.append([-T[s,*carry,h],t])
                if h==2: F.append([B[i,j],t])
                else:
                    F.append([B[i,j],-T[1-s,*inner,h-1],t])
                    F.append([-t,T[s,i,j,h-1]])
            if d>=7: F.append([B[i,j],-T[1-s,*inner,7]])

# Outside-in paths ending at i with predecessor >=j (s=0), or
# ending at j with predecessor <=i (s=1). Concatenating at the
# shared endpoint with a strictly interior continuation is exact.
A={}
for d in reversed(range(1,24)):
    for i in range(24-d):
        j=i+d
        for s in (0,1):
            carry=(i,j+1) if s==0 else (i-1,j)
            prior=(i-1,j) if s==0 else (i,j+1)
            cont=(i,j-1) if s==0 else (i+1,j)
            for h in range(2,8):
                c=A.get((s,*carry,h))
                p=A.get((1-s,*prior,h-1))
                if h>2 and not (c or p): continue
                t=A[s,i,j,h]=F.nv+1
                if c: F.append([-c,t])
                if h==2: F.append([B[i,j],t])
                elif p: F.append([B[i,j],-p,t])
                if h>2: F.append([-t,A[s,i,j,h-1]])
                k=T.get((s,*cont,9-h))
                if k: F.append([-t,-k])
            p=A.get((1-s,*prior,7))
            if p: F.append([B[i,j],-p])

for i,j in edges:
    if j==i+1 or (i,j)==(0,23): continue
    t=F.nv+1
    for k in V:
        if k not in (i,j):
            F.append([-edge(i,k),-edge(j,k),t if i<k<j else -t])
orders=((0,7,1,6,2,5,3,4),(7,0,6,1,5,2,4,3))
for lo in V:
    for hi in range(lo+7,min(24,lo+11)):
        for mid in combinations(range(lo+1,hi),6):
            vs=(lo,*mid,hi)
            for order in orders:
                F.append([edge(vs[x],vs[y]) for x,y in pairwise(order)])

walk=(0,10,1,9,4,8,6,7)
split=[edge(x,y) for x,y in pairwise(walk)]
def certify(model,units):
    pos={x for x in model if x>0}
    assert all((u>0)==(abs(u) in pos) for u in units)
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
    print("lex-pair LSB blue mask",hex(mask),"blue edges",mask.bit_count(),
          "8-subsets/direct/reflected",n8,dr,rf,"4-subsets/perimeters",n4,cy,flush=True)
    assert (n8,dr,rf,n4,cy)==(735471,0,0,10626,0)
    (out/"witness.txt").write_text(hex(mask)+"\n")

def branch(r):
    units=[-x for x in split[:r-1]]+[split[r-1]]
    f=CNF(from_clauses=F.clauses+[[u] for u in units])
    cnf,path=out/f"b{r}.cnf",out/f"b{r}.lrat"
    f.to_file(str(cnf))
    t=monotonic()
    res,model,stats=prove(version,f.clauses,path)
    print("branch",r,"units",units,"status",res,"conflicts",stats["conflicts"],
          "solve seconds",round(monotonic()-t,2),flush=True)
    if res:
        certify(model,units)
        return
    subprocess.run([check,str(cnf),str(path)],check=True)
    with path.open("rb") as p:
        print("branch",r,"verified; bytes",path.stat().st_size,"SHA256",
              hashlib.file_digest(p,"sha256").hexdigest(),"total seconds",
              round(monotonic()-t,2),flush=True)
    (out/f"checked{r}").touch()

print("two-sided CNF",F.nv,len(F.clauses),"solver",version,flush=True)
ctx=get_context("fork")
start=monotonic()
for r,limit in ((3,150),(2,75),(1,40)):
    available=min(limit,273-(monotonic()-start))
    if available<3: break
    p=ctx.Process(target=branch,args=(r,))
    p.start()
    p.join(available)
    if p.is_alive():
        p.terminate()
        p.join()
        print("branch",r,"budget expired; not certified",flush=True)
    elif p.exitcode:
        print("branch",r,"child exit",p.exitcode,"not certified",flush=True)
    if (out/"witness.txt").exists(): break
```
