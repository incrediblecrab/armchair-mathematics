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

start = monotonic()
out = Path(mkdtemp(prefix="r84-last-", dir=".")).resolve()
print("artifacts", out, flush=True)

checker = r'''
#include <cstdio>
#include <cstdlib>
#include <cctype>
#include <vector>
using namespace std;
struct Input {
 FILE *f;
 Input(const char *p): f(fopen(p,"rb")) {if(!f)abort();setvbuf(f,0,_IOFBF,1<<20);}
 int token(int &v) {
   int c=getc_unlocked(f);
   while(c!=EOF && isspace(c))c=getc_unlocked(f);
   if(c==EOF)return 0;
   if(c=='d')return 2;
   bool neg=c=='-';if(neg)c=getc_unlocked(f);
   if(c<'0'||c>'9')abort();
   v=0;do {v=10*v+c-'0'; c=getc_unlocked(f);}while(c>='0'&&c<='9');
   if(c!=EOF&&!isspace(c))abort();
   if(neg)v=-v;
   return 1;
 }
 int num(){int v;if(token(v)!=1)abort();return v;}
};
int main(int argc,char **argv){
 if(argc!=3)return 1;
 Input f(argv[1]),p(argv[2]);int nv,nc;
 if(fscanf(f.f,"p cnf %d %d",&nv,&nc)!=2)return 2;
 vector<vector<int>> db(nc+1);vector<char> live(nc+1,1);live[0]=0;
 for(int i=1;i<=nc;i++)for(int x;(x=f.num());)db[i].push_back(x);
 vector<int> val(nv+1);int tick=0;long long hints=0;
 for(;;){
   int id,x;int k=p.token(id);
   if(k!=1||id<0)return 3;
   k=p.token(x);
   if(k==2){
     while((x=p.num()))if(x>0 && x<(int)db.size()){
       vector<int>().swap(db[x]);live[x]=0;
     }
     continue;
   }
   if(k!=1||id<1)return 4;
   ++tick;bool conflict=false;
   vector<int> clause;
   auto put=[&](int lit){
     int a=abs(lit);
     if(a>=(int)val.size())val.resize(a+1);
     int tag=lit>0?tick:-tick;
     if(val[a]==-tag)conflict=true;else val[a]=tag;
   };
   while(x){clause.push_back(x);put(-x);x=p.num();}
   while((x=p.num())){
     ++hints;
     if(x<0)return 5;
     if(conflict)continue;
     if(x>=(int)live.size()||!live[x])return 6;
     int un=0,unit=0;bool satisfied=false;
     for(int y:db[x]){
       int a=abs(y),v=a<(int)val.size()?val[a]:0;
       int tag=y>0?tick:-tick;
       if(v==tag){satisfied=true;break;}
       if(v!=-tag){++un;unit=y;}
     }
     if(!satisfied && un==0)conflict=true;
     else if(!satisfied && un==1)put(unit);
   }
   if(!conflict){fprintf(stderr,"unverified addition %d id %d\n",tick,id);return 7;}
   if(clause.empty()){
     printf("CHECKED empty clause; additions %d; hints %lld\n",tick,hints);return 0;
   }
   if(id>=(int)db.size()){db.resize(id+1);live.resize(id+1);}
   db[id].swap(clause);live[id]=1;
 }
}
'''
(out/"check.cpp").write_text(checker)
check = str(out/"check")
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",
                str(out/"check.cpp"),"-o",check],check=True)
tiny, test = out/"tiny.cnf", out/"tiny.lrat"
tiny.write_text("p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
for text, expected in [("5 0 1 2 3 4 0\n",False),
                       ("8 1 0 1 2 0\n6 0 8 3 4 0\n",True)]:
    test.write_text(text)
    assert (subprocess.run([check,str(tiny),str(test)],capture_output=True).returncode==0)==expected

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
        if k not in (i,j): F.append([-edge(i,k),-edge(j,k),t if i<k<j else -t])
orders=((0,7,1,6,2,5,3,4),(7,0,6,1,5,2,4,3))
for lo in V:
    for hi in range(lo+7,min(24,lo+11)):
        for mid in combinations(range(lo+1,hi),6):
            vs=(lo,*mid,hi)
            for order in orders: F.append([edge(vs[x],vs[y]) for x,y in pairwise(order)])
assert (F.nv,len(F.clauses))==(5852,36444)

# The six checked refutations imply that EVERY avoider has (0,10)
# blue. Reversing all 24 vertices preserves avoidance, so (13,23)
# is also blue in every avoider. Neither edge is a heuristic assumption.
z=F.nv+1
for u in (edge(0,10),edge(13,23)):
    F.extend([[u,z],[u,-z]])

# Of a coloring and its reversal, keep a representative whose endpoint
# signature is lexicographically <= its reflected signature (red=0).
ks=(1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22)
wins=[]
for k in ks:
    a,b=edge(0,k),edge(23,23-k)
    F.append([-a,b,*wins])
    w=F.nv+1
    F.extend([[-w,-a],[-w,b]])
    wins.append(w)

def certify(model):
    pos={x for x in model if x>0}
    mask=sum(1<<k for k in range(276) if k+1 in pos)
    print("candidate lex-pair LSB blue mask",hex(mask),flush=True)
    b=[[0]*24 for _ in V]
    for k,(i,j) in enumerate(edges): b[i][j]=b[j][i]=(mask>>k)&1
    assert b[0][10] and b[13][23]
    assert tuple(b[0][k] for k in ks)<=tuple(b[23][23-k] for k in ks)
    dr=rf=cy=n8=n4=0
    for a,c,e,g,h,f,d,z in combinations(V,8):
        n8+=1
        dr+=not (b[a][z] or b[z][c] or b[c][d] or b[d][e] or b[e][f] or b[f][g] or b[g][h])
        rf+=not (b[z][a] or b[a][d] or b[d][c] or b[c][f] or b[f][e] or b[e][h] or b[h][g])
    for a,c,d,z in combinations(V,4):
        n4+=1
        cy+=b[a][c]*b[c][d]*b[d][z]*b[z][a]
    print("blue edges",mask.bit_count(),"8-subsets/direct/reflected",n8,dr,rf,
          "4-subsets/perimeters",n4,cy,flush=True)
    assert (n8,dr,rf,n4,cy)==(735471,0,0,10626,0)
    (out/"witness.txt").write_text(hex(mask)+"\n")

cnf,proof=out/"branch1.cnf",out/"branch1.lrat"
F.to_file(str(cnf))
print("branch 1, including reflected consequence and lex representative:",
      F.nv,"variables",len(F.clauses),"clauses",flush=True)

def solve():
    with proof.open("w+b") as trace:
        with Cadical195() as s:
            s.configure({"lrat":1,"binary":0,"factor":0})
            pysolvers.cadical195_tracepr(s.cadical,trace)
            s.append_formula(F.clauses)
            res=s.solve()
            print("branch 1 status",res,"conflicts",s.accum_stats()["conflicts"],
                  "elapsed",round(monotonic()-start,2),flush=True)
            if res: certify(s.get_model())
    if not res:
        print("retained LRAT bytes",proof.stat().st_size,"starting replay",flush=True)
        subprocess.run([check,str(cnf),str(proof)],check=True)
        with proof.open("rb") as fp:
            print("branch 1 VERIFIED; SHA256",hashlib.file_digest(fp,"sha256").hexdigest(),
                  "elapsed",round(monotonic()-start,2),flush=True)

worker=get_context("fork").Process(target=solve)
worker.start()
worker.join(max(1,291-(monotonic()-start)))
if worker.is_alive():
    worker.terminate()
    worker.join()
    print("branch 1 budget expired; no checked verdict",flush=True)
elif worker.exitcode:
    print("branch 1 child exit",worker.exitcode,"no checked verdict",flush=True)
```
