```python
from itertools import combinations, pairwise
from pathlib import Path
from tempfile import mkdtemp
from multiprocessing import get_context
from time import monotonic
import hashlib, shutil, subprocess
import pysolvers
from pysat.formula import CNF
from pysat.solvers import Cadical195

out = Path(mkdtemp(prefix="r84-hints-", dir=".")).resolve()
start = monotonic()
print("artifacts", out, flush=True)

# Clause IDs are lookup keys, not a purported topological sorting.
# Every successful lookup refers either to an input clause or to a
# previously checked addition. Overwriting a key is safe after the check.
src = r'''
#include <cstdio>
#include <cstdlib>
#include <cctype>
#include <algorithm>
#include <vector>
using namespace std;
struct Input{
 FILE *f;
 Input(const char*p):f(fopen(p,"rb")){if(!f)abort();setvbuf(f,0,_IOFBF,1<<20);}
 int tok(int &v){
   int c=getc_unlocked(f);while(c!=EOF&&isspace(c))c=getc_unlocked(f);
   if(c==EOF)return 0;if(c=='d')return 2;
   bool neg=c=='-';if(neg)c=getc_unlocked(f);
   if(c<'0'||c>'9'){fprintf(stderr,"unexpected byte %d\n",c);return -1;}
   v=0;do{v=10*v+c-'0';c=getc_unlocked(f);}while(c>='0'&&c<='9');
   if(c!=EOF&&!isspace(c))abort();if(neg)v=-v;return 1;
 }
 int num(){int v;if(tok(v)!=1)abort();return v;}
};
int main(int argc,char**argv){
 if(argc!=3)return 1;
 Input f(argv[1]),p(argv[2]);int nv,nc;
 if(fscanf(f.f,"p cnf %d %d",&nv,&nc)!=2)return 2;
 vector<vector<int>> db(nc+1);vector<char> live(nc+1,1);live[0]=0;
 for(int i=1;i<=nc;i++)for(int x;(x=f.num());)db[i].push_back(x);
 vector<int> val(nv+1);int tick=0,prev=nc;long long hints=0,nonmon=0;
 for(;;){
   int id,x;int k=p.tok(id);
   if(k==0){fprintf(stderr,"end without checked empty; checked %d\n",tick);return 3;}
   if(k!=1||id<0)return 4;
   k=p.tok(x);
   if(k==2){
      while((x=p.num()))if(x>0 && x<(int)db.size()){
        vector<int>().swap(db[x]);live[x]=0;
      }
      continue;
   }
   if(k!=1||id<1)return 5;
   if(id<=prev)nonmon++;prev=id;
   ++tick;bool conflict=false;
   vector<int> clause;
   auto put=[&](int lit){
      int a=abs(lit);
      if(a>=(int)val.size())val.resize(a+1);
      int tag=lit>0?tick:-tick;
      if(val[a]==-tag)conflict=true;else val[a]=tag;
   };
   while(x){clause.push_back(x);put(-x);x=p.num();}
   int missing_refs=0,firstmissing=0;
   while((x=p.num())){
      ++hints;
      if(x<0){fprintf(stderr,"RAT hint %d in addition %d id %d\n",x,tick,id);return 6;}
      if(conflict)continue;
      if(x>=(int)live.size()||!live[x]){
        if(!missing_refs++)firstmissing=x;
        continue;
      }
      int unit=0,un=0;bool satisfied=false;
      for(int y:db[x]){
         int a=abs(y),v=(a<(int)val.size()?val[a]:0);
         int tag=y>0?tick:-tick;
         if(v==tag){satisfied=true;break;}
         if(v!=-tag){unit=y;++un;}
      }
      if(!satisfied && un==0)conflict=true;
      else if(!satisfied && un==1)put(unit);
   }
   if(!conflict){
      fprintf(stderr,"non-RUP addition %d, id %d, length %zu, missing refs %d (first %d), offset %ld\n",
              tick,id,clause.size(),missing_refs,firstmissing,ftell(p.f));return 7;
   }
   if(clause.empty()){
      printf("CHECKED empty: additions %d, hints %lld, out-of-order IDs %lld\n",tick,hints,nonmon);
      return 0;
   }
   if(id>=(int)db.size()){db.resize(id+1);live.resize(id+1);}
   db[id].swap(clause);live[id]=1;
 }
}
'''
(out/"check.cpp").write_text(src)
check = str(out/"check")
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(out/"check.cpp"),
                "-o",check],check=True)
tiny = out/"tiny.cnf"
tiny.write_text("p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
p = out/"tiny.lrat"
for trace,expected in [("5 0 1 2 3 4 0\n",False),
                       ("8 1 0 1 2 0\n6 0 8 3 4 0\n",True)]:
    p.write_text(trace)
    assert (subprocess.run([check,str(tiny),str(p)],capture_output=True).returncode==0)==expected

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
            for order in orders: F.append([edge(vs[x],vs[y]) for x,y in pairwise(order)])
assert (F.nv,len(F.clauses))==(5852,36444)
split=[edge(x,y) for x,y in pairwise((0,10,1,9,4,8,6,7))]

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

def branch(r,small=False):
    units=[-x for x in split[:r-1]]+[split[r-1]]
    # Avoid any derived level-zero clauses interleaving with original
    # input IDs while importing branch units through the incremental API.
    z=F.nv+1
    f=CNF(from_clauses=F.clauses+[[u,lit] for u in units for lit in (z,-z)])
    cnf,path=out/f"b{r}.cnf",out/f"b{r}.lrat"
    f.to_file(str(cnf))
    t=monotonic()
    with path.open("w+b") as trace:
        with Cadical195() as s:
            s.configure({"lrat":1,"binary":0,"factor":0})
            pysolvers.cadical195_tracepr(s.cadical,trace)
            s.append_formula(f.clauses)
            res=s.solve()
            stats=s.accum_stats()
            if res: certify(s.get_model(),units)
    print("branch",r,"units",units,"status",res,"conflicts",stats["conflicts"],
          "bytes",path.stat().st_size,"solve seconds",round(monotonic()-t,2),flush=True)
    if res: return
    proc=subprocess.run([check,str(cnf),str(path)],capture_output=True)
    print("branch",r,"replay exit",proc.returncode,proc.stdout.decode(),proc.stderr.decode(),
          flush=True)
    if proc.returncode:
        with path.open("rb") as fp:
            print("initial proof records",repr(fp.read(1200)),flush=True)
        return
    with path.open("rb") as fp:
        print("branch",r,"verified SHA256",hashlib.file_digest(fp,"sha256").hexdigest(),
              "total seconds",round(monotonic()-t,2),flush=True)
    (out/f"checked{r}").touch()

# The cheap branch is a full-format integration test, not a substitute
# for a check on any of the outstanding branches.
branch(7)
if not (out/"checked7").is_file(): raise SystemExit
ctx=get_context("fork")
for r,limit in [(3,116),(2,240),(1,240)]:
    available=min(limit,285-(monotonic()-start))
    if available<8: break
    worker=ctx.Process(target=branch,args=(r,))
    worker.start()
    worker.join(available)
    if worker.is_alive():
        worker.terminate()
        worker.join()
        print("branch",r,"budget expired; not certified",flush=True)
    elif worker.exitcode:
        print("branch",r,"child exit",worker.exitcode,flush=True)
    if (out/"witness.txt").exists(): break
```
