```python
from itertools import combinations
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory, TemporaryFile
from time import monotonic
import os, shutil, subprocess
from pysat.solvers import Glucose4

start = monotonic()
N = 26
pairs = list(combinations(range(N), 2))
E = {p:i for i,p in enumerate(pairs, 1)}
F = []
nv = len(E)

def fresh():
    global nv
    nv += 1
    return nv

def either(x,y):
    z = fresh()
    F.extend([[-x,z], [-y,z], [x,y,-z]])
    return z

P, S = {}, {}
for e in range(4,N):
    for b in range(1,e-2):
        x = -E[b-1,e]
        P[b,e] = x if b == 1 else either(P[b-1,e],x)
for d in range(3,N-1):
    for b in range(d-2,0,-1):
        x = -E[b+1,d]
        S[b,d] = x if b == d-2 else either(S[b+1,d],x)
for b in range(1,N-3):
    for d in range(b+2,N-1):
        for e in range(d+1,N):
            F.append([E[b,d],E[b,e],-S[b,d],-P[b,e]])

for s in range(N-6):
    prev = {j:E[s,j] for j in range(s+1,N-5)}
    for t in range(3,8):
        cur = {}
        for j in range(s+t-1,N-(7-t)):
            z = cur[j] = fresh()
            for i in range(s+t-2,j):
                F.append([-prev[i],-E[i,j],z])
            if t == 7:
                F.append([-z,-E[s,j]])
        prev = cur

cnf = (f"p cnf {nv} {len(F)}\n" +
       "".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
ch = sha256(cnf).hexdigest()
assert ch == "cb8c416f439fb7a15cd7dea7066c768c977d0d7dfef57b00adc5f6c583ae0819"
print("Regenerated unrestricted CNF:", nv, len(F), ch, flush=True)

Q = [list(range(i,i+4)) for i in range(2,22,4)]
blue = set()
for block in [[0,1], *Q, [22,23,24]]:
    blue.update(combinations(block,2))
blue.update((0,j) for j in Q[0][:3])
for A,B in zip(Q,Q[1:]):
    blue.update((A[-1],j) for j in B[:3])
blue.update((i,j) for i in [0,1] for j in [22,23,24] if (i,j)!=(0,24))
blue.update((B[2],24) for B in Q)
blue.add((21,24))
hints = []
for twin in (1,2,3):  # First three phase vectors from turn 1; never clauses.
    v = list(range(25))
    v.insert(twin,twin)
    hints.append([E[i,j] if v[i]!=v[j] and (v[i],v[j]) not in blue else -E[i,j]
                  for i,j in pairs])

native = r'''
#include <algorithm>
#include <charconv>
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
struct W { int id, blocker; };
struct C { vector<int> lits; bool live; };
struct Checker {
    int n;
    vector<int8_t> val;
    vector<int> trail;
    size_t head=0;
    vector<vector<int>> binary;
    vector<vector<W>> watches;
    vector<C> db;
    unordered_multimap<uint64_t,int> ids;
    explicit Checker(int n):n(n),val(2*n),binary(2*n),watches(2*n) {}
    uint64_t key(const vector<int>& v) const {
        uint64_t h=0;
        for(int x:v) {
            uint64_t t=x+UINT64_C(0x9e3779b97f4a7c15);
            t=(t^(t>>30))*UINT64_C(0xbf58476d1ce4e5b9);
            t=(t^(t>>27))*UINT64_C(0x94d049bb133111eb);
            h+=t^(t>>31);
        }
        return h;
    }
    bool put(int x) {
        if(val[x]) return val[x]>0;
        val[x]=1; val[x^1]=-1; trail.push_back(x); return true;
    }
    bool propagate() {
        while(head<trail.size()) {
            int p=trail[head++];
            for(int q:binary[p]) if(!put(q)) return false;
            auto& ws=watches[p];
            size_t i=0,out=0,end=ws.size();
            while(i<end) {
                W w=ws[i++];
                if(!db[w.id].live) continue;
                if(val[w.blocker]>0) { ws[out++]=w; continue; }
                auto& v=db[w.id].lits;
                if(v[0]==(p^1)) swap(v[0],v[1]);
                if(v[1]!=(p^1)) throw runtime_error("invalid watch");
                int other=v[0];
                if(val[other]<=0) {
                    size_t k=2;
                    while(k<v.size() && val[v[k]]<0) ++k;
                    if(k<v.size()) {
                        swap(v[1],v[k]);
                        watches[v[1]^1].push_back({w.id,other});
                        continue;
                    }
                }
                ws[out++]={w.id,other};
                if(!put(other)) {
                    while(i<end) ws[out++]=ws[i++];
                    ws.resize(out);
                    return false;
                }
            }
            ws.resize(out);
        }
        return true;
    }
    bool add(const vector<int>& c) {
        int a=-1,b=-1;
        for(int i=0;i<(int)c.size();++i) {
            if(val[c[i]]>0) return true;
            if(val[c[i]]==0) { if(a<0) a=i; else if(b<0) b=i; }
        }
        if(a<0) return false;
        if(b<0) return put(c[a]) && propagate();
        if(c.size()==2) {
            binary[c[0]^1].push_back(c[1]);
            binary[c[1]^1].push_back(c[0]);
            return true;
        }
        int id=db.size();
        ids.emplace(key(c),id); db.push_back({c,true});
        auto& v=db.back().lits;
        swap(v[0],v[a]); swap(v[1],v[b]);
        watches[v[0]^1].push_back({id,v[1]});
        watches[v[1]^1].push_back({id,v[0]});
        return true;
    }
    void del(const vector<int>& c) {
        if(c.size()<3) return;
        auto r=ids.equal_range(key(c));
        for(auto it=r.first;it!=r.second;++it) {
            auto& d=db[it->second];
            if(d.lits.size()==c.size() && is_permutation(c.begin(),c.end(),d.lits.begin())) {
                d.live=false; vector<int>().swap(d.lits); ids.erase(it); return;
            }
        }
    }
    bool rup(const vector<int>& c) {
        size_t mark=trail.size();
        if(head!=mark) throw runtime_error("unpropagated root");
        bool ok=true;
        for(int x:c) if(!put(x^1)) { ok=false; break; }
        if(ok) ok=propagate();
        while(trail.size()>mark) {
            int x=trail.back(); trail.pop_back(); val[x]=val[x^1]=0;
        }
        head=mark; return !ok;
    }
    void parse(const string& s, size_t i, vector<int>& c) const {
        c.clear(); const char *p=s.data()+i,*e=s.data()+s.size();
        while(p<e) {
            while(p<e && (*p==' ' || *p=='\t' || *p=='\r')) ++p;
            if(p==e) break;
            int x=0; auto r=from_chars(p,e,x);
            if(r.ec!=errc()) throw runtime_error("invalid integer");
            p=r.ptr;
            if(!x) {
                while(p<e && (*p==' ' || *p=='\t' || *p=='\r')) ++p;
                if(p!=e) throw runtime_error("trailing data");
                return;
            }
            if(x>n || x < -n) throw runtime_error("invalid literal");
            c.push_back(2*(abs(x)-1)+(x<0));
        }
        throw runtime_error("unterminated clause");
    }
};
int main(int argc,char** argv) {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    ifstream f(argv[1]); string s,t,u; int n=0,m=0;
    getline(f,s); istringstream hdr(s); hdr>>t>>u>>n>>m;
    if(t!="p" || u!="cnf" || n!=1837 || m!=11320) throw runtime_error("wrong CNF");
    Checker ck(n); vector<int> c;
    for(int i=0;i<m;++i) {
        if(!getline(f,s)) throw runtime_error("truncated CNF");
        ck.parse(s,0,c);
        if(!ck.add(c)) throw runtime_error("unexpected input root conflict");
    }
    long long line=0,adds=0;
    while(getline(cin,s)) {
        ++line;
        if(s.empty()) continue;
        bool d=s[0]=='d';
        ck.parse(s,d?1:0,c);
        if(d) { ck.del(c); continue; }
        if(!ck.rup(c)) {
            cerr<<"NOT RUP at line "<<line<<" after "<<adds<<" additions: "<<s<<endl;
            return 2;
        }
        ++adds;
        if(!ck.add(c)) {
            cout<<"VERIFIED "<<line<<" "<<adds<<" "<<(c.empty()?0:1)<<endl;
            return 0;
        }
        if(adds%200000==0) cout<<"RUP verified additions "<<adds<<endl;
    }
    cerr<<"No verified root contradiction"<<endl; return 3;
}
'''

with TemporaryDirectory(prefix="mc7-check-") as tmp:
    work = Path(tmp)
    (work/"instance.cnf").write_bytes(cnf)
    (work/"check.cpp").write_text(native)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17",str(work/"check.cpp"),"-o",str(work/"check")],
                   check=True)
    with Glucose4(bootstrap_with=F, with_proof=True) as solver:
        result = None
        rounds = 0
        while result is None:
            if rounds < 3:
                solver.set_phases(hints[rounds])
            solver.conf_budget(6000 if rounds < 3 else 20000)
            result = solver.solve_limited()
            rounds += 1
        print("Unrestricted solver:",result,"rounds:",rounds,"stats:",solver.accum_stats(),
              "elapsed:",round(monotonic()-start,1),flush=True)
        if result:
            model = set(solver.get_model())
            R = [[False]*N for _ in range(N)]
            for (i,j),x in E.items():
                R[i][j] = R[j][i] = x in model
            nr = sum(R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][f] and R[f][g] and R[a][g]
                     for a,b,c,d,e,f,g in combinations(range(N),7))
            nb = sum(not (R[a][e] or R[b][e] or R[b][d] or R[c][d])
                     for a,b,c,d,e in combinations(range(N),5))
            print("Lex i<j, 1=red:", "".join(str(int(R[i][j])) for i,j in pairs),
                  "counts:",(nr,657800),(nb,65780),flush=True)
            assert nr == nb == 0
        else:
            raw = getattr(solver,"prfile",None)
            if raw is not None:
                proof = os.fdopen(os.dup(raw.fileno()),"rb")
            else:
                proof = TemporaryFile("w+b")
                for line in solver.get_proof():
                    proof.write(line.encode()+b"\n")
                proof.flush()

    if result is False:
        with proof:
            proof.seek(0,os.SEEK_END)
            print("Proof bytes:",proof.tell(),flush=True)
            proof.seek(0)
            end = adds = implicit = None
            with subprocess.Popen([str(work/"check"),str(work/"instance.cnf")],stdin=proof,
                                  stdout=subprocess.PIPE,text=True) as proc:
                for line in proc.stdout:
                    print(line.rstrip(), "elapsed:",round(monotonic()-start,1),flush=True)
                    if line.startswith("VERIFIED "):
                        end,adds,implicit = map(int,line.split()[1:])
                assert proc.wait()==0 and end is not None, "Independent RUP replay failed"
            proof.seek(0)
            digest = sha256()
            count = 0
            for i,line in enumerate(proof,1):
                if line.strip() and not line.startswith(b"d"):
                    digest.update(b" ".join(line.split())+b"\n")
                    count += 1
                if i == end:
                    break
            assert count == adds
            if implicit:
                digest.update(b"0\n")
            print("Checked additions including empty:",adds+implicit,
                  "checked-prefix SHA256:",digest.hexdigest(),flush=True)
```
