```python
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path
from random import Random
from time import monotonic, sleep
import shutil
import subprocess
import tempfile
from pysat.solvers import Glucose4, Minisat22

V = range(25)
E = list(combinations(V, 2))
X = {e:i for i,e in enumerate(E, 1)}
anchor = int("250e76b67def3bbd7ddf7abbd57bbbf776ff2077effdfbe8e7ffce7ffddfbf1fff900f9ddc0", 16)
out = Path(tempfile.mkdtemp(prefix="ap422e-", dir=".")).resolve()
hint = out / "hint"
winner = out / "winner"
start = monotonic()

def clauses():
    for vs in combinations(V, 5):
        yield [-X[e] for e in combinations(vs, 2)]
    for a,b,c,d,e,f in combinations(V, 6):
        yield [X[a,f], X[b,f], X[b,e], X[c,e], X[c,d]]

def word(mask):
    return "".join(str((mask >> i) & 1) for i in range(300))

def decode(bits):
    assert len(bits) == 300 and set(bits) <= {"0","1"}
    return sum((c == "1") << i for i,c in enumerate(bits))

def check(mask, label):
    red = {e for i,e in enumerate(E) if (mask >> i) & 1}
    nk = sum(all(e in red for e in combinations(vs,2)) for vs in combinations(V,5))
    np = 0
    for vs in combinations(V,6):
        a,b,c,d,e,f = vs
        walk = [a,f,b,e,c,d]
        np += all(tuple(sorted(uv)) not in red for uv in zip(walk,walk[1:]))
    print(label, "red edges", len(red), "red K5", nk, "blue AP6", np,
          "lex red mask", hex(mask), flush=True)
    return nk,np

# Focused SAT local search using the *individual* direct-CNF clauses.
# Adaptive weights distinguish two different obstructions even when their
# unweighted counts agree. Only independently checked assignments count.
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct C { int v[10],len,w=1,sat=0,x=0,pos=-1,want; };
vector<C> cs;
vector<int> occ[301],bad;
using Bits=array<int,301>;
Bits bit,makev,brk,age;
mt19937 rng(2542206);
int pick(int n){return rng()%n;}
void addbad(int j){cs[j].pos=bad.size();bad.push_back(j);}
void delbad(int j){
    int p=cs[j].pos,k=bad.back();
    bad[p]=k;cs[k].pos=p;bad.pop_back();cs[j].pos=-1;
}
void init(){
    bad.clear();makev={};brk={};age={};
    for(int j=0;j<(int)cs.size();j++){
        C &c=cs[j];c.w=1;c.sat=c.x=0;c.pos=-1;
        for(int q=0;q<c.len;q++){
            int v=c.v[q];
            if(bit[v]==c.want){c.sat++;c.x^=v;}
        }
        if(!c.sat){
            addbad(j);for(int q=0;q<c.len;q++)makev[c.v[q]]++;
        }else if(c.sat==1)brk[c.x]++;
    }
}
void flip(int v){
    bit[v]^=1;
    for(int j:occ[v]){
        C &c=cs[j];int w=c.w;
        if(c.sat==1)brk[c.x]-=w;
        c.x^=v;
        if(bit[v]==c.want){
            if(c.sat++==0){
                delbad(j);
                for(int q=0;q<c.len;q++)makev[c.v[q]]-=w;
            }
        }else if(--c.sat==0){
            addbad(j);
            for(int q=0;q<c.len;q++)makev[c.v[q]]+=w;
        }
        if(c.sat==1)brk[c.x]+=w;
    }
}
void save(const string &dst){
    string tmp=dst+".tmp";
    {ofstream f(tmp);for(int i=1;i<=300;i++)f<<bit[i];f<<'\n';}
    if(rename(tmp.c_str(),dst.c_str()))exit(2);
}
int main(int argc,char **argv){
    ifstream in(argv[1]);int ct;in>>ct;
    cs.reserve(ct);
    for(int j=0;j<ct;j++){
        C c{};int x;while(in>>x && x){
            c.want=(x>0);int v=abs(x);c.v[c.len++]=v;occ[v].push_back(j);
        }
        cs.push_back(c);
    }
    string initial;ifstream(argv[2])>>initial;
    Bits orig{};for(int i=1;i<=300;i++)orig[i]=initial[i-1]-'0';
    vector<Bits> pool={orig};int best=2,stamp=-10000,total=0;
    for(int round=0;;round++){
        bit=pool[pick(pool.size())];
        int perturb=round?pick(17):0;
        for(int i=0;i<perturb;i++)bit[1+pick(300)]^=1;
        init();int length=4000+pick(16000), noise=3+pick(12);
        for(int step=1;step<=length;step++,total++){
            int n=bad.size();
            if(n<best){
                best=n;save(argv[3]);
                cout<<"focused direct CNF "<<total<<" violated clauses "<<best<<endl;
                if(!n){save(argv[4]);return 0;}
            }
            if(n<=best+1 && total-stamp>150){
                stamp=total;
                if(pool.size()<60)pool.push_back(bit);
                else pool[1+pick(pool.size()-1)]=bit;
                save(argv[2]);
            }
            C &c=cs[bad[pick(n)]];
            int lowest=1000000000;
            for(int i=0;i<c.len;i++){
                int v=c.v[i];lowest=min(lowest,brk[v]-makev[v]);
            }
            if(lowest>=0 && pick(3)==0){
                for(int j:bad){
                    C &d=cs[j];d.w++;
                    for(int i=0;i<d.len;i++)makev[d.v[i]]++;
                }
            }
            int v=c.v[pick(c.len)];
            if(pick(100)>=noise){
                int val=1000000000;
                for(int i=0;i<c.len;i++){
                    int u=c.v[i];
                    int cost=128*(brk[u]-makev[u])+pick(75)
                             + (step-age[u]<5 ? 105:0);
                    if(cost<val){val=cost;v=u;}
                }
            }
            age[v]=step;flip(v);
        }
    }
}
'''

def compact():
    # U[i,j]: some blue aj with a<i; S[i,j]: some blue id with i<d<j.
    # Q[i,j]: blue af,bf prefix outside ij, with b=i and f>j.
    # W[i,j]: blue ce,cd suffix inside ij, with e=j and i<c<d<j.
    def table(offset):
        return {e:offset+x for e,x in X.items()}
    U,S,Q,W = (table(300*i) for i in range(1,5))
    def either(y,a,b):
        return [[-a,y],[-b,y],[-y,a,b]]
    def or_and(y,a,b,c):
        return [[-a,y],[-b,-c,y],[-y,a,b],[-y,a,c]]
    for i,j in E:
        if i:
            yield from either(U[i,j],U[i-1,j],-X[i-1,j])
        else:
            yield [-U[i,j]]
        if j>i+1:
            yield from either(S[i,j],S[i,j-1],-X[i,j-1])
            yield from or_and(W[i,j],W[i+1,j],-X[i+1,j],S[i+1,j])
        else:
            yield [-S[i,j]]
            yield [-W[i,j]]
        if j<24:
            yield from or_and(Q[i,j],Q[i,j+1],-X[i,j+1],U[i,j+1])
        else:
            yield [-Q[i,j]]
        yield [X[i,j],-Q[i,j],-W[i,j]]
    T = {}
    for z,vs in enumerate(combinations(V,3),1501):
        T[vs]=z
        es=[X[e] for e in combinations(vs,2)]
        yield [z]+[-x for x in es]
        for x in es:
            yield [-z,x]
    for a,b,c,d,e in combinations(V,5):
        yield [-T[a,b,c],-T[a,b,d],-T[a,b,e],-T[c,d,e]]

def maskof(model):
    return sum(1 << (x-1) for x in model if 1 <= x <= 300)

def phases(mask):
    return [i if mask >> (i-1) & 1 else -i for i in range(1,301)]

def gethint():
    return decode(hint.read_text().strip())

def announce(mask, label):
    assert check(mask,label)==(0,0)
    p=out/(label+".bits")
    p.write_text(word(mask))
    p.replace(winner)

def check_rup(proof):
    # Keeping deleted clauses only strengthens propagation. Accept a derivation
    # only if every addition up to contradiction passes this independent test.
    with Minisat22(bootstrap_with=clauses()) as checker:
        for i,line in enumerate(proof,1):
            if line.startswith("d"):
                continue
            c=list(map(int,line.split()))
            if not c or c[-1]!=0:
                return False,i
            c=c[:-1]
            consistent,_=checker.propagate(assumptions=[-x for x in c])
            if consistent:
                return False,i
            if not c or not checker.add_clause(c,no_return=False):
                return True,i
    return False,0

def direct(mask):
    with Glucose4(bootstrap_with=clauses(),with_proof=True) as s:
        s.set_phases(phases(mask))
        res=s.solve()
        if res:
            announce(maskof(s.get_model()),"direct-SAT")
        else:
            proof=s.get_proof()
            assert proof
            path=out/"direct.drat"
            with path.open("w") as f:
                for line in proof:
                    print(line,file=f)
            print("Direct refutation, not yet checked:",path,flush=True)
            print("Independent direct-CNF RUP check",check_rup(proof),flush=True)

def neighbourhoods():
    r=Random(625422)
    trials=0
    cform=list(compact())
    while monotonic()-start<225 and not winner.exists():
        with Glucose4(bootstrap_with=cform,with_proof=True) as s:
            for j in range(192):
                if winner.exists() or monotonic()-start>=225:
                    break
                m=anchor if j%5==0 else gethint()
                ph=phases(m)
                s.set_phases(ph)
                core=set(r.sample(list(V),r.randint(9,20)))
                lo=r.randrange(15)
                hi=lo+r.randint(5,11)
                density=r.uniform(.15,.55)
                mode=j%4
                fixed=[]
                for (a,b),i in X.items():
                    keep=((a in core and b in core) if mode==0 else
                          (a in core or b in core) and r.random()<density if mode==1 else
                          not (lo<=a<=hi or lo<=b<=hi) if mode==2 else
                          r.random()<density)
                    if keep:
                        fixed.append(ph[i-1])
                if j%32==31:
                    fixed=[]
                s.conf_budget(1800 if fixed else 6500)
                res=s.solve_limited(assumptions=fixed)
                trials+=1
                if res is True:
                    m=maskof(s.get_model())
                    announce(m,"neighbourhood-SAT")
                    break
                if res is False and not fixed:
                    print("Compact unrestricted UNSAT, retry on original",flush=True)
                    direct(m)
                    return
    print("Neighbourhood trials",trials,"switching to unrestricted direct CNF",flush=True)
    m=decode(winner.read_text().strip()) if winner.exists() else gethint()
    direct(m)

if __name__=="__main__":
    print("Artifacts:",out,flush=True)
    assert check(anchor,"starting assignment")== (0,2)
    hint.write_text(word(anchor))
    best=out/"best"
    best.write_text(word(anchor))
    h=None
    cc=shutil.which("g++") or shutil.which("clang++")
    if cc:
        cpp=out/"focus.cpp"
        cpp.write_text(src)
        exe=out/"focus"
        res=subprocess.run([cc,"-std=c++17","-O3","-march=native",str(cpp),"-o",str(exe)],
                           capture_output=True,text=True)
        if res.returncode:
            print("Compiler:",res.stderr[:1000],flush=True)
        else:
            cnf=out/"clauses"
            with cnf.open("w") as f:
                print(230230,file=f)
                count=0
                for c in clauses():
                    f.write(" ".join(map(str,c))+" 0\n")
                    count+=1
                assert count==230230
            h=subprocess.Popen([str(exe),str(cnf),str(hint),str(best),str(winner)])
    p=get_context("fork").Process(target=neighbourhoods)
    p.start()
    seen=False
    try:
        while monotonic()-start<281 and p.is_alive():
            if winner.exists() and not seen:
                assert check(decode(winner.read_text().strip()),"parent certificate")== (0,0)
                seen=True
            sleep(.25)
    finally:
        if h is not None and h.poll() is None:
            h.terminate()
            h.wait()
        if p.is_alive():
            p.terminate()
            p.join()
            print("Final direct worker timed out; timeout is not a bound",flush=True)
        else:
            p.join()
            print("SAT worker exit",p.exitcode,flush=True)
    if winner.exists():
        assert check(decode(winner.read_text().strip()),"final certificate")== (0,0)
    else:
        check(decode(best.read_text().strip()),"best focused assignment")
```
