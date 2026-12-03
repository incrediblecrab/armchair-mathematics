```python
from pathlib import Path
from itertools import combinations
from tempfile import mkdtemp
from time import monotonic
import hashlib
import os
import shutil
import subprocess

start = monotonic()
out = Path("/tmp/mc4-ap7-dp-c16bo1st")
if not all((out / f).is_file() for f in ("compact.cnf", "compact.drat")):
    from pysat.solvers import Cadical195
    out = Path(mkdtemp(prefix="mc4-ap7-proof-"))
    V = range(1, 22)
    edges = list(combinations(V, 2))
    x = {e: k for k, e in enumerate(edges, 1)}
    seed = {e for e in edges if e[1] - e[0] <= 6}
    phase = [n if e in seed else -n for e, n in x.items()]
    clauses = []

    def new(pref):
        n = len(phase) + 1
        phase.append(n if pref else -n)
        return n

    def neg(v):
        return not v if type(v) is bool else -v

    def pref(v):
        return v if type(v) is bool else phase[v-1] > 0

    def add(*vs):
        if not any(v is True for v in vs):
            clauses.append([v for v in vs if v is not False])

    for i, j in edges:
        if j == i+1 or (i, j) == (1, 21):
            continue
        y = new(any((i,z) not in seed and (z,j) not in seed for z in range(i+1,j)))
        for z in V:
            if z not in (i,j):
                add(x[tuple(sorted((i,z)))], x[tuple(sorted((z,j)))],
                    y if i < z < j else -y)
    for a,b,c,d in combinations(V, 4):
        add(x[a,b], x[b,c], x[c,d], x[a,d])
    D = {}
    for t in range(1,7):
        for span in range(t,21):
            for i in range(1,22-span):
                j = i+span
                if t % 2:
                    p = D.get((t,i+1,j), False)
                    h = D.get((t-1,i,j-1), t == 1)
                else:
                    p = D.get((t,i,j-1), False)
                    h = D[t-1,i+1,j]
                b = x[i,j]
                if t == 6:
                    add(-b,neg(h))
                else:
                    y = D[t,i,j] = new(pref(p) or (pref(b) and pref(h)))
                    add(neg(p),y)
                    add(-b,neg(h),y)
                    add(-y,p,b)
                    add(-y,p,h)
    (out/"compact.cnf").write_text(f"p cnf {len(phase)} {len(clauses)}\n" +
        "".join(" ".join(map(str,c))+" 0\n" for c in clauses))
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        s.set_phases(phase)
        result = None
        while result is None and monotonic()-start < 215:
            s.conf_budget(30000)
            result = s.solve_limited()
        assert result is False, result
        pf = os.fdopen(os.dup(s.prfile.fileno()), "rb")
    with pf, (out/"compact.drat").open("wb") as dest:
        pf.seek(0)
        shutil.copyfileobj(pf, dest)

cnf, proof = out/"compact.cnf", out/"compact.drat"
def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
assert digest(cnf) == "3e00216d0c0e6afd027467c7475f3565ff91e2f035123a802303e0b7286682b7"
print("Retained artifacts:", out, "proof bytes:", proof.stat().st_size,
      "proof sha256:", digest(proof), flush=True)

checker_dir = Path(mkdtemp(prefix="mc4-ap7-checker-"))
src = checker_dir/"verify.cpp"
src.write_text(r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Clause = vector<int>;
// Literal 2*v is positive, 2*v+1 negative; xor 1 gives the complement.
void demand(bool ok, const string& msg) { if (!ok) throw runtime_error(msg); }
struct Hash {
    size_t operator()(const Clause& c) const {
        uint64_t h=1469598103934665603ULL;
        for (int l:c) h=(h^l)*1099511628211ULL;
        return h;
    }
};
struct Entry { Clause c; bool live; };
struct DB {
    vector<Entry> db;
    unordered_map<Clause, vector<int>, Hash> ids;
    vector<vector<int>> watch,occ;
    vector<int> units,trail;
    vector<signed char> val;
    int empties=0;
    long long nRUP=0,nRAT=0,nRes=0,nDel=0,nAbsent=0;
    void grow(int l) {
        demand(l>=2 && l<10000000,"invalid literal");
        size_t n=(l|1)+1;
        if (n>val.size()) { val.resize(n); watch.resize(n); occ.resize(n); }
    }
    static Clause key(Clause c) {
        sort(c.begin(),c.end());
        c.erase(unique(c.begin(),c.end()),c.end());
        return c;
    }
    void insert(Clause c) {
        c=key(move(c));
        int id=db.size();
        ids[c].push_back(id);
        for (int l:c) occ[l].push_back(id);
        if (c.empty()) ++empties;
        else if (c.size()==1) units.push_back(id);
        else { watch[c[0]].push_back(id); watch[c[1]].push_back(id); }
        db.push_back({move(c),true});
    }
    void remove(Clause c) {
        auto it=ids.find(key(move(c)));
        if (it==ids.end()) { ++nAbsent; return; }
        int id=it->second.back();
        it->second.pop_back();
        if (it->second.empty()) ids.erase(it);
        if (db[id].c.empty()) --empties;
        db[id].live=false;
        Clause().swap(db[id].c);
        ++nDel;
    }
    bool assign(int l) {
        if (val[l]) return val[l]>0;
        val[l]=1; val[l^1]=-1; trail.push_back(l);
        return true;
    }
    bool rup(const Clause& goal) {
        for (int l:trail) val[l]=val[l^1]=0;
        trail.clear();
        if (empties) return true;
        for (int l:goal) if (!assign(l^1)) return true;
        for (int id:units)
            if (db[id].live && !assign(db[id].c[0])) return true;
        for (size_t q=0;q<trail.size();++q) {
            int bad=trail[q]^1;
            auto& w=watch[bad];
            for (size_t i=0;i<w.size();) {
                int id=w[i];
                if (!db[id].live) { w[i]=w.back(); w.pop_back(); continue; }
                auto& c=db[id].c;
                if (c[0]!=bad) swap(c[0],c[1]);
                if (c[0]!=bad) throw runtime_error("watch invariant");
                if (val[c[1]]>0) { ++i; continue; }
                size_t k=2;
                while (k<c.size() && val[c[k]]<0) ++k;
                if (k<c.size()) {
                    swap(c[0],c[k]);
                    watch[c[0]].push_back(id);
                    w[i]=w.back(); w.pop_back();
                } else {
                    if (!assign(c[1])) return true;
                    ++i;
                }
            }
        }
        return false;
    }
    bool justify(const Clause& c) {
        if (rup(c)) { ++nRUP; return true; }
        if (c.empty()) return false;
        int p=c[0];
        for (int id:occ[p^1]) if (db[id].live) {
            Clause resolvent;
            for (int l:c) if (l!=p) resolvent.push_back(l);
            for (int l:db[id].c) if (l!=(p^1)) resolvent.push_back(l);
            if (!rup(resolvent)) return false;
            ++nRes;
        }
        ++nRAT;
        return true;
    }
};
int lit(int v) { return 2*abs(v)+(v<0); }

int main(int argc,char** argv) {
    try {
        demand(argc==3,"expected CNF and proof");
        DB f;
        ifstream input(argv[1]);
        string p,cnf; int nv,nc;
        demand(bool(input>>p>>cnf>>nv>>nc) && p=="p" && cnf=="cnf","bad header");
        f.grow(2*nv+1);
        for (int i=0;i<nc;++i) {
            int v; Clause c;
            while (true) {
                demand(bool(input>>v),"truncated CNF");
                if (!v) break;
                demand(v>=-nv && v<=nv,"bad input variable");
                c.push_back(lit(v));
            }
            f.insert(move(c));
        }
        string extra; demand(!(input>>extra),"extra CNF data");
        ifstream proof(argv[2],ios::binary);
        demand(bool(proof),"cannot open proof");
        char sample[4096]; proof.read(sample,sizeof(sample));
        bool binary=find(sample,sample+proof.gcount(),'\0')!=sample+proof.gcount();
        proof.clear(); proof.seekg(0);
        long long steps=0;
        while (true) {
            Clause c; bool del=false;
            if (binary) {
                int op=proof.get();
                demand(op=='a'||op=='d',"bad binary opcode or no derived empty clause");
                del=(op=='d');
                while (true) {
                    int b=proof.get(); demand(b!=EOF,"truncated binary clause");
                    if (!b) break;
                    uint64_t x=0; int sh=0;
                    while (true) {
                        x|=uint64_t(b&127)<<sh;
                        if (!(b&128)) break;
                        sh+=7; demand(sh<32,"oversize literal");
                        b=proof.get(); demand(b!=EOF,"truncated integer");
                    }
                    demand(x>=2 && x<10000000,"bad proof variable");
                    f.grow(int(x)); c.push_back(int(x));
                }
            } else {
                string line; demand(bool(getline(proof,line)),"no derived empty clause");
                istringstream ls(line); ls>>ws;
                if (ls.peek()==EOF || ls.peek()=='c') continue;
                if (ls.peek()=='d') { ls.get(); del=true; }
                else if (ls.peek()=='a') ls.get();
                int v;
                while (true) {
                    demand(bool(ls>>v),"bad text proof clause");
                    if (!v) break;
                    demand(v>=-4999999 && v<=4999999,"oversize variable");
                    f.grow(lit(v)); c.push_back(lit(v));
                }
                demand(!(ls>>extra),"trailing clause data");
            }
            ++steps;
            if (del) { f.remove(move(c)); continue; }
            if (!f.justify(c)) {
                cerr<<"Unjustified addition at step "<<steps<<" (length "<<c.size()<<")\n";
                return 1;
            }
            if (c.empty()) {
                cout<<"VERIFIED empty clause at step "<<steps
                    <<"; RUP "<<f.nRUP<<", RAT "<<f.nRAT
                    <<", RAT resolvents "<<f.nRes<<", deletions "<<f.nDel
                    <<", absent deletions "<<f.nAbsent<<endl;
                return 0;
            }
            f.insert(move(c));
        }
    } catch (const exception& e) { cerr<<e.what()<<endl; return 2; }
}
''')
cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cxx, "C++ compiler unavailable"
exe = checker_dir/"verify"
subprocess.run([cxx,"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
print("Independent forward RUP/RAT checker:", src, flush=True)
try:
    chk = subprocess.run([str(exe),str(cnf),str(proof)],
                         timeout=max(1, 285-(monotonic()-start)))
    print("checker exit:", chk.returncode, "elapsed seconds:", round(monotonic()-start,2))
except subprocess.TimeoutExpired:
    print("Proof retained, but checking did not finish in this run.")
```
