```python
from hashlib import file_digest
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess
from pysat.solvers import Glucose4

# Rebuild the balanced instance and check its proof in the same run.
V = range(27)
E = {p: i for i, p in enumerate(combinations(V, 2), 1)}
A, B, C = (range(i, i + 9) for i in (0, 9, 18))
F, aux = [], {}

def flag(*key):
    if key not in aux:
        aux[key] = 352 + len(aux)
    return aux[key]

S = [flag("source", i) for i in V]
for block in (A, B, C):
    F.extend(([S[block[0]]], [-S[block[-1]]]))
    for i, j in combinations(block, 2):
        F.extend(([-E[i,j], S[i]], [-E[i,j], -S[j]]))
    for i, j, k in combinations(block, 3):
        F.append([-E[i,j], -E[j,k]])
    paths = [[(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)]
             for a,b,c,d,e,f,g in combinations(range(9), 7)]
    good = []
    for w in range(128):
        word = (w << 1) | 1
        if all(any((word >> i) & 1 and not ((word >> j) & 1) for i,j in p)
               for p in paths):
            good.append(w)
    assert len(good) == 55
    projections = [{w & mask for w in good} for mask in range(128)]
    for mask, supported in enumerate(projections):
        indices = [h for h in range(7) if mask >> h & 1]
        v = mask
        while True:
            if v not in supported and all(
                (v & ~(1 << h)) in projections[mask ^ (1 << h)] for h in indices
            ):
                F.append([(-1 if v >> h & 1 else 1)*S[block[h+1]] for h in indices])
            if not v:
                break
            v = (v-1) & mask

red = 0
for a,b,c,d,e in combinations(V, 5):
    if a in A and c in B and e in C and not (b in B and d in B):
        F.append([-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[a,e]])
        red += 1
assert red == 34992
for X,Y in [(A,B),(B,C)]:
    for i in X:
        for j in Y:
            for h in range(i+1,j):
                F.append([-E[i,h],-E[h,j],flag("two",i,j)])
for a in A:
    for c in B:
        for e in C:
            F.append([-flag("two",a,c),-flag("two",c,e),-E[a,e]])

outer, inner = {}, {}
for b in range(1,22):
    for g in range(b+5,27):
        for a in range(b):
            F.append([E[a,g],E[b,g],flag("agb",b,g)])
        for f in range(b+4,g):
            F.append([-flag("agb",b,g),E[b,f],flag("agbf",b,f)])
            outer.setdefault((b,f), []).extend((a,g) for a in range(b))
for c in range(2,23):
    for e in range(c+2,25):
        for d in range(c+1,e):
            F.append([E[c,e],E[d,e],flag("ced",c,e)])
        for f in range(e+1,26):
            F.append([-flag("ced",c,e),E[c,f],flag("fced",c,f)])
            inner.setdefault((c,f), []).extend((d,e) for d in range(c+1,e))
expanded = bytearray(888030)
from math import comb
choose = [[comb(v,i) if i <= v else 0 for i in range(8)] for v in V]
for f in range(5,26):
    for b in range(1,f-3):
        for c in range(b+1,f-2):
            F.append([-flag("agbf",b,f),-flag("fced",c,f)])
            for a,g in outer[b,f]:
                for d,e in inner[c,f]:
                    assert a < b < c < d < e < f < g
                    rank = (choose[a][1]+choose[b][2]+choose[c][3]+choose[d][4]
                            +choose[e][5]+choose[f][6]+choose[g][7])
                    assert not expanded[rank]
                    expanded[rank] = 1
assert all(expanded)
print("Blue DP expands to all", len(expanded), "ordered seven-tuples exactly once.", flush=True)
for a in range(21):
    for b,c,d,e,f,g in combinations(range(a+1,min(27,a+11)),6):
        F.append([E[a,g],E[b,g],E[b,f],E[c,f],E[c,e],E[d,e]])

checker = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

struct W { int id, blocker; };
struct DB {
    int n;
    vector<signed char> val;
    vector<int> trail;
    vector<vector<int>> clauses;
    vector<vector<W>> watches;
    unordered_multimap<uint64_t,int> learned;
    DB(int n): n(n), val(2*n+2), watches(2*n+2) { trail.reserve(n); }
    int lit(int x) {
        if (!x || x < -n || x > n) throw runtime_error("invalid literal");
        return 2*(x<0 ? -x : x)+(x<0);
    }
    static uint64_t key(const vector<int>& a) {
        uint64_t h=0;
        for (int x:a) {
            uint64_t z=uint64_t(x)+0x9e3779b97f4a7c15ULL;
            z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
            z=(z^(z>>27))*0x94d049bb133111ebULL;
            h+=z^(z>>31);
        }
        return h;
    }
    bool put(int x) {
        if (val[x]) return val[x]>0;
        val[x]=1; val[x^1]=-1; trail.push_back(x); return true;
    }
    bool prop(size_t q) {
        while (q<trail.size()) {
            int f=trail[q++]^1;
            auto& ws=watches[f];
            size_t j=0;
            for (size_t i=0;i<ws.size();++i) {
                W w=ws[i];
                if (val[w.blocker]>0) { ws[j++]=w; continue; }
                auto& c=clauses[w.id];
                if (c.empty()) continue;
                if (c[0]==f) swap(c[0],c[1]);
                if (c[1]!=f) throw runtime_error("invalid watch");
                int first=c[0];
                w.blocker=first;
                if (val[first]>0) { ws[j++]=w; continue; }
                size_t k=2;
                while (k<c.size() && val[c[k]]<0) ++k;
                if (k<c.size()) {
                    swap(c[k],c[1]);
                    watches[c[1]].push_back(w);
                    continue;
                }
                ws[j++]=w;
                if (!put(first)) {
                    for (++i;i<ws.size();++i) ws[j++]=ws[i];
                    ws.resize(j); return false;
                }
            }
            ws.resize(j);
        }
        return true;
    }
    bool insert(vector<int> a,bool learned_clause) {
        auto h=learned_clause ? key(a) : 0;
        size_t j=0;
        for (int x:a) {
            if (val[x]>0) return true;
            if (!val[x]) a[j++]=x;
        }
        a.resize(j);
        if (!j) return false;
        if (j==1) {
            size_t q=trail.size();
            return put(a[0]) && prop(q);
        }
        int id=clauses.size();
        watches[a[0]].push_back({id,a[1]});
        watches[a[1]].push_back({id,a[0]});
        clauses.push_back(move(a));
        if (learned_clause) learned.emplace(h,id);
        return true;
    }
    void erase(const vector<int>& a) {
        // Even a hash collision here only removes a previously verified clause.
        auto it=learned.find(key(a));
        if (it!=learned.end()) {
            vector<int>().swap(clauses[it->second]);
            learned.erase(it);
        }
    }
    bool rup(const vector<int>& a) {
        size_t base=trail.size();
        bool ok=true;
        for (int x:a) if (!put(x^1)) { ok=false; break; }
        if (ok) ok=prop(base);
        while (trail.size()>base) {
            int x=trail.back(); trail.pop_back(); val[x]=val[x^1]=0;
        }
        return !ok;
    }
};
constexpr int END=-2000000000, DEL=END+1;
int token() {
    int c;
    do { c=getchar_unlocked(); } while (c!=EOF && c<=32);
    if (c==EOF) return END;
    if (c=='d') return DEL;
    bool neg=c=='-';
    if (neg) c=getchar_unlocked();
    if (c<'0'||c>'9') throw runtime_error("invalid token");
    int v=0;
    do { v=10*v+c-'0'; c=getchar_unlocked(); } while (c>='0' && c<='9');
    if (c!=EOF && c>32) throw runtime_error("invalid boundary");
    return neg ? -v : v;
}
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    ifstream in(argv[1]);
    string p,cnf; int n,m;
    if (!(in>>p>>cnf>>n>>m) || p!="p" || cnf!="cnf") return 2;
    DB db(n);
    for (int i=0;i<m;i++) {
        vector<int>a; int x;
        while (in>>x && x) a.push_back(db.lit(x));
        if (!in) return 2;
        if (!db.insert(move(a),false)) { cout<<"VERIFIED input unit conflict\n"; return 0; }
    }
    long long adds=0,dels=0;
    for (;;) {
        int x=token();
        if (x==END) { cerr<<"no derived contradiction\n"; return 3; }
        bool del=x==DEL;
        if (del) x=token();
        vector<int>a;
        for (;x;x=token()) a.push_back(db.lit(x));
        if (del) { ++dels; db.erase(a); continue; }
        if (!db.rup(a)) { cerr<<"non-RUP addition "<<adds+1<<"\n"; return 4; }
        if (a.empty()) {
            cout<<"VERIFIED empty clause after "<<adds<<" nonempty RUP additions and "
                <<dels<<" deletions\n"; return 0;
        }
        ++adds;
        if (!db.insert(move(a),true)) {
            cout<<"VERIFIED root unit conflict after "<<adds<<" nonempty RUP additions and "
                <<dels<<" deletions\n"; return 0;
        }
    }
}
'''
def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()

with TemporaryDirectory(prefix="balanced-replay-") as tmp:
    root = Path(tmp)
    cnf, proof, exe = (root / s for s in ("input.cnf","balanced.drup","rup"))
    with cnf.open("wb") as out:
        out.write(f"p cnf {351+len(aux)} {len(F)}\n".encode())
        for cl in F:
            out.write((" ".join(map(str,cl))+" 0\n").encode())
    ch = digest(cnf)
    print("Balanced CNF SHA256:", ch, flush=True)
    assert ch == "347b058af2165a8ba646259ebea06716b74c017454f48fab4d02f41ab9407e84"
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17","-x","c++","-","-o",str(exe)],
                   input=checker,text=True,check=True)
    t = monotonic()
    with Glucose4(bootstrap_with=F, with_proof=True) as solver:
        assert solver.solve() is False
        print("Balanced UNSAT, solve seconds:", round(monotonic()-t,2), flush=True)
        with proof.open("wb") as out:
            stream = getattr(solver, "prfile", None)
            if stream is not None:
                stream.seek(0)
                shutil.copyfileobj(stream, out, 1 << 20)
            else:
                for step in solver.get_proof():
                    out.write((step+"\n").encode())
    ph = digest(proof)
    print("Balanced DRUP bytes:", proof.stat().st_size, "SHA256:", ph,
          "identical to previous run:",
          ph == "426eded0a32391625509d47e1898bd971823812c0c6c8b4d4b4e8220ae5fe08e",
          flush=True)
    t = monotonic()
    with proof.open("rb") as stream:
        subprocess.run([str(exe), str(cnf)], stdin=stream, check=True)
    print("Balanced independent check seconds:", round(monotonic()-t,2), flush=True)
```
