```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from multiprocessing import get_context
from hashlib import file_digest
import subprocess
import networkx as nx
import pysolvers
from pysat.solvers import Cadical195

start = monotonic()
pairs = lambda n: combinations(range(n), 2)

def instance(p, o, w):
    nv, clauses = 0, []
    def new():
        nonlocal nv
        nv += 1
        return nv
    def matrix(n, entry):
        E = [[0]*n for _ in range(n)]
        for i,j in pairs(n):
            E[i][j] = E[j][i] = entry(i,j)
        return E
    def avoid(E, width):
        n = len(E)
        def allowed(t,i,j):
            return width == 5 or t != 5-width or not i<13<=j
        D = {(u,v):-E[i][j] for i,j in pairs(n) if allowed(1,i,j)
             for u,v in ((i,j),(j,i))}
        for t in range(2,6):
            nxt = {}
            for i,j in pairs(n):
                if j-i<t or not allowed(t,i,j):
                    continue
                for u,v in ((i,j),(j,i)):
                    tail = []
                    if t<5:
                        nxt[u,v] = new()
                        tail = [nxt[u,v]]
                    for k in range(i+1,j):
                        if (v,k) in D:
                            clauses.append([E[u][v],-D[v,k]]+tail)
            D = nxt
        B = {1:{(i,j):E[i][j] for i,j in pairs(n)}}
        for t in (2,3):
            B[t] = {}
            for i,j in pairs(n):
                if j-i>=t:
                    z = B[t][i,j] = new()
                    for k in range(i+t-1,j):
                        clauses.append([-B[t-1][i,k],-E[k][j],z])
        for i,j in pairs(n):
            for k in range(i+2,j-2):
                clauses.append([-E[i][j],-B[2][i,k],-B[3][k,j]])
    S = matrix(26,lambda i,j:new())
    avoid(S,5)
    v = list(range(p,26,2))+list(range(o,o+14))
    E = matrix(27,lambda i,j:new() if i<13<=j else S[v[i]][v[j]])
    avoid(E,w)
    return nv,clauses,S,E

# Verify hinted refutations using only unit propagation, independently of
# CaDiCaL. Deletions can be ignored: every retained lemma was proved implied.
checker = r'''
#include <cstdio>
#include <cstdlib>
#include <cctype>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
int integer(const char *&p) {
    while (*p && isspace((unsigned char)*p)) ++p;
    int sign=1, v=0;
    if (*p=='-') {sign=-1; ++p;}
    if (!isdigit((unsigned char)*p)) throw runtime_error("expected integer");
    while (isdigit((unsigned char)*p)) v=10*v+(*p++-'0');
    return sign*v;
}
int main(int argc,char **argv) {
    ifstream input(argv[1]);
    int n,m,x;
    input>>n>>m;
    vector<vector<int>> db(m+1);
    for(int i=1;i<=m;i++) while(input>>x && x) db[i].push_back(x);
    if(!input) return 2;
    vector<int> val(n+1);
    int stamp=0, last=m;
    ifstream pf(argv[2],ios::binary);
    string line;
    while(getline(pf,line)) {
        const char *p=line.c_str();
        if(!*p || *p=='c' || *p=='d') continue;
        int id=integer(p);
        while(*p && isspace((unsigned char)*p)) ++p;
        if(*p=='d') continue;
        if(id<=last || id>20000000) return 3;
        last=id;
        db.resize(id+1);
        vector<int> c;
        ++stamp;
        bool contradiction=false;
        while((x=integer(p))) {
            int v=abs(x);
            if(v>n) return 4;
            int force=x>0?-stamp:stamp;
            if(val[v]==-force) contradiction=true;
            val[v]=force;
            c.push_back(x);
        }
        while((x=integer(p))) {
            if(contradiction || x<0) continue;
            if(x>=id || db[x].empty()) return 5;
            int unit=0;
            bool skip=false;
            for(int lit:db[x]) {
                int a=val[abs(lit)];
                int good=lit>0?stamp:-stamp;
                if(a==good) {skip=true; break;}
                if(a!=-good) {
                    if(unit && unit!=lit) {skip=true; break;}
                    unit=lit;
                }
            }
            if(skip) continue;
            if(!unit) contradiction=true;
            else val[abs(unit)]=unit>0?stamp:-stamp;
        }
        if(!contradiction) {
            cerr<<"not proved by positive unit hints at id "<<id<<"\n";
            return 6;
        }
        if(c.empty()) {
            cout<<"verified additions through empty clause: "<<stamp
                <<"; empty clause id: "<<id<<"\n";
            return 0;
        }
        db[id].swap(c);
    }
    return 7;
}
'''

def prove(cnf, path):
    s = Cadical195()
    s.configure({"lrat":1,"binary":0})
    s.prfile = open(path,"w+b")
    pysolvers.cadical195_tracepr(s.cadical,s.prfile)
    s.append_formula(cnf)
    answer = s.solve()
    s.delete()
    if answer is not False:
        raise RuntimeError("expected an UNSAT result")

def checked_run(directory, name, nv, cnf, budget):
    inp,proof = directory/"input",directory/"proof"
    with inp.open("w") as f:
        print(nv,len(cnf),file=f)
        f.writelines(" ".join(map(str,c))+" 0\n" for c in cnf)
    proof.unlink(missing_ok=True)
    job = get_context("fork").Process(target=prove,args=(cnf,str(proof)))
    job.start()
    job.join(budget)
    if job.is_alive():
        job.terminate()
        job.join()
        print(name,"proof generation timed out",flush=True)
        return False
    if job.exitcode or not proof.exists():
        print(name,"proof generation failed",job.exitcode,flush=True)
        return False
    with proof.open("rb") as f:
        prefix=f.read(40)
    if not prefix[:1].isdigit():
        print(name,"not an ASCII LRAT trace; prefix",repr(prefix),flush=True)
        return False
    result=subprocess.run([str(directory/"check"),str(inp),str(proof)],
                          capture_output=True,text=True,timeout=32)
    print(name,"checker exit",result.returncode,
          (result.stdout+result.stderr).strip(),"proof bytes",proof.stat().st_size,
          flush=True)
    if result.returncode==0 and name!="probe":
        with proof.open("rb") as f:
            print("LRAT SHA256",file_digest(f,"sha256").hexdigest(),flush=True)
    return result.returncode==0

with TemporaryDirectory() as d:
    d=Path(d)
    (d/"check.cpp").write_text(checker)
    subprocess.run(["g++","-std=c++17","-O2",str(d/"check.cpp"),"-o",str(d/"check")],
                   check=True)
    if checked_run(d,"probe",2,[[1,2],[1,-2],[-1,2],[-1,-2]],6):
        for p,o in ((0,0),(0,12),(1,0),(1,12)):
            nv,cnf,_,_=instance(p,o,3)
            assert (nv,len(cnf))==(4806,44508)
            available=269-(monotonic()-start)
            if available<8:
                break
            checked_run(d,("width-three universal exclusion",p,o),nv,cnf,
                        min(56,available-5))

# Resolve the two previously inconclusive width-two searches if time remains.
# A model at width two is NOT a counterexample unless its full scan is zero.
def scan(E,pos):
    A=[[v in pos for v in row] for row in E]
    f,r,b=[0]*6,[0]*6,0
    for i,j,k,l,m,n in combinations(range(len(E)),6):
        b+=int(A[i][j] and A[j][k] and A[k][l] and A[l][m] and A[m][n] and A[i][n])
        if not (A[i][n] or A[j][m] or A[k][l]):
            h=sum(x<13 for x in (i,j,k,l,m,n))
            f[(0,1,3,5,4,2,0)[h]]+=not(A[j][n] or A[k][m])
            r[(0,2,4,5,3,1,0)[h]]+=not(A[i][m] or A[j][l])
    G=nx.Graph()
    G.add_nodes_from(range(len(E)))
    G.add_edges_from((i,j) for i,j in pairs(len(E)) if A[i][j])
    return f,r,b,nx.to_graph6_bytes(G,header=False).strip().decode()

samples=[
    r'Y?TQfb[{F{^y~_~}~yF~s~|j~yF~|F~~B~~s~~|D^~~t~~}j~~{~~}_?',
    r'Y?ibdB|{Fq^l~O~y~yF~T~}b~~n~oF~}V~~i~~wa~~~j~~m~~}_V~~{?',
    r'Y?TQeby~f_^o~s~u^wF~p~~B~{F~~N~~Z~~_~~zD^~~t~~}j~~{~~~??',
    r'Y@@gFVgwfy^O~o~w^}f~u~{B~}N~}F~}R~~v~~wE~~}~~~Wv~~C~~~o?',
    r'Y?ibdBt{F}~G~l~O^{n~i~|B~|F~}V~~R~~g~~}A~~~j~~{V~|{~~~??',
    r'Y@?FNZ_znW^_~y~o^|f~{~yB~}N~}V~~v~~?~~zn~~OZ~~t~~~g~~~_?',
    r'Y?Trbbo~Vy^o~|~w^{F~z~~B~|f~wF~~V~~i~~wF~~{P~~}~~~_b~~{?',
    r'Y?\rbbz{F}^q~o~]^yF~s~zj~wF~|F~~B~~s~~{C^~~~~~ob~~{~~~_?']
for p in (0,1):
    left=282-(monotonic()-start)
    if left<2:
        break
    end=monotonic()+left/(2-p)
    nv,cnf,S,E=instance(p,0,2)
    with Cadical195(bootstrap_with=cnf) as s:
        ans=None
        for g in samples:
            H=nx.from_graph6_bytes(g.encode())
            for flip in (False,True):
                fixed=[S[i][j]*(1 if H.has_edge(25-i if flip else i,25-j if flip else j)
                                else -1) for i,j in pairs(26)]
                s.conf_budget(1000)
                if s.solve_limited(assumptions=fixed) is True:
                    ans=True
                    break
            if ans is True or monotonic()>end:
                break
        while ans is None and monotonic()<end:
            s.conf_budget(5000)
            ans=s.solve_limited()
        print("width two, first 14, parity",p,"universal instance SAT?",ans,flush=True)
        if ans is True:
            pos={v for v in s.get_model() if v>0}
            sf,sr,sb,seed=scan(S,pos)
            f,r,b,join=scan(E,pos)
            assert sum(sf)+sum(sr)+sb+sum(f[:3])+sum(r[:3])+b==0
            print("seed",repr(seed),"join",repr(join),"full counts by width",f,r,b,flush=True)
```
