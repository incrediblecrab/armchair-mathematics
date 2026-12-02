```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from time import monotonic
import os
import shutil
import subprocess
from pysat.solvers import Glucose4

V = range(27)
pairs = list(combinations(V, 2))
E = {p: i for i, p in enumerate(pairs, 1)}

def build(sizes):
    blocks, start = [], 0
    for m in sizes:
        blocks.append(range(start, start + m))
        start += m
    A, B, C = blocks
    F, aux = [], {}
    def flag(*key):
        if key not in aux:
            aux[key] = 352 + len(aux)
        return aux[key]
    S = [flag("source", i) for i in V]
    for block in blocks:
        F.extend(([S[block[0]]], [-S[block[-1]]]))
        for i,j in combinations(block, 2):
            F.extend(([-E[i,j], S[i]], [-E[i,j], -S[j]]))
        for i,j,k in combinations(block, 3):
            F.append([-E[i,j], -E[j,k]])
        m = len(block)
        paths = [[(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)]
                 for a,b,c,d,e,f,g in combinations(range(m), 7)]
        good = []
        for w in range(1 << (m-2)):
            word = (w << 1) | 1
            if all(any((word >> i) & 1 and not ((word >> j) & 1)
                       for i,j in path) for path in paths):
                good.append(w)
        projection = [{w & mask for w in good} for mask in range(1 << (m-2))]
        before = len(F)
        for mask, supported in enumerate(projection):
            indices = [h for h in range(m-2) if mask >> h & 1]
            v = mask
            while True:
                if v not in supported and all(
                    (v & ~(1 << h)) in projection[mask ^ (1 << h)] for h in indices
                ):
                    F.append([(-1 if v >> h & 1 else 1)*S[block[h+1]] for h in indices])
                if v == 0:
                    break
                v = (v-1) & mask
        print("interval", m, "admissible words", len(good), "/", 1 << (m-2),
              "word blockers", len(F)-before, flush=True)

    red = 0
    for a,b,c,d,e in combinations(V, 5):
        if a in A and c in B and e in C and not (b in B and d in B):
            F.append([-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[a,e]])
            red += 1
    assert red == sum(len(X)*(len(Y)*(len(Y)-1)//2)*(len(Z)*(len(Z)-1)//2)
                      for X,Y,Z in [(A,B,C),(B,A,C),(C,A,B)])
    for X,Y in [(A,B),(B,C)]:
        for i in X:
            for j in Y:
                for h in range(i+1,j):
                    F.append([-E[i,h],-E[h,j],flag("two",i,j)])
    for a in A:
        for c in B:
            for e in C:
                F.append([-flag("two",a,c),-flag("two",c,e),-E[a,e]])
    for b in range(1,22):
        for g in range(b+5,27):
            for a in range(b):
                F.append([E[a,g],E[b,g],flag("agb",b,g)])
            for f in range(b+4,g):
                F.append([-flag("agb",b,g),E[b,f],flag("agbf",b,f)])
    for c in range(2,23):
        for e in range(c+2,25):
            for d in range(c+1,e):
                F.append([E[c,e],E[d,e],flag("ced",c,e)])
            for f in range(e+1,26):
                F.append([-flag("ced",c,e),E[c,f],flag("fced",c,f)])
    for f in range(5,26):
        for b in range(1,f-3):
            for c in range(b+1,f-2):
                F.append([-flag("agbf",b,f),-flag("fced",c,f)])
    for a in range(21):
        for b,c,d,e,f,g in combinations(range(a+1,min(27,a+11)),6):
            F.append([E[a,g],E[b,g],E[b,f],E[c,f],E[c,e],E[d,e]])
    return F, 351+len(aux), red

def verify_model(model, sizes):
    positive = {x for x in model if x > 0}
    bits = "".join(str(int(E[p] in positive)) for p in pairs)
    print("CANDIDATE", sizes, "lexicographic bits (1=red)", bits, flush=True)
    red = {p for p,bit in zip(pairs,bits,strict=True) if bit == "1"}
    nr = nb = n5 = n7 = 0
    for a,b,c,d,e in combinations(V,5):
        n5 += 1
        nr += all(p in red for p in ((a,b),(b,c),(c,d),(d,e),(a,e)))
    for a,b,c,d,e,f,g in combinations(V,7):
        n7 += 1
        nb += all(p not in red for p in ((a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    print("EXHAUSTIVE", sizes, nr, "/", n5, nb, "/", n7, flush=True)
    assert (nr,n5,nb,n7) == (0,80730,0,888030)

# A standalone forward RUP checker. It retains the input clauses and permanent
# unit consequences, but honors deletions of learned clauses to limit propagation.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct W {int id, block;};
struct DB {
    int n;
    vector<signed char> val;
    vector<int> trail;
    vector<vector<int>> clauses;
    vector<vector<W>> watches;
    unordered_multimap<uint64_t,int> learned;
    DB(int n):n(n),val(2*n+2),watches(2*n+2){trail.reserve(n);}
    int lit(int x) {
        if(x==0 || x < -n || x > n) throw runtime_error("invalid variable");
        return 2*abs(x)+(x<0);
    }
    static uint64_t key(const vector<int>& a){
        uint64_t k=0;
        for(int x:a){
            uint64_t z=uint64_t(x)+0x9e3779b97f4a7c15ULL;
            z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
            z=(z^(z>>27))*0x94d049bb133111ebULL;
            k+=z^(z>>31);
        }
        return k;
    }
    bool put(int l){
        if(val[l]) return val[l]>0;
        val[l]=1; val[l^1]=-1; trail.push_back(l); return true;
    }
    bool prop(size_t q){
        while(q<trail.size()){
            int f=trail[q++]^1;
            auto& ws=watches[f];
            size_t j=0;
            for(size_t i=0;i<ws.size();++i){
                W w=ws[i];
                if(val[w.block]>0){ws[j++]=w;continue;}
                auto& c=clauses[w.id];
                if(c.empty()) continue;
                if(c[0]==f) swap(c[0],c[1]);
                if(c[1]!=f) throw runtime_error("invalid watch");
                int first=c[0];
                w.block=first;
                if(val[first]>0){ws[j++]=w;continue;}
                size_t k=2;
                while(k<c.size() && val[c[k]]<0) ++k;
                if(k<c.size()){
                    swap(c[k],c[1]);
                    watches[c[1]].push_back(w);
                    continue;
                }
                ws[j++]=w;
                if(!put(first)){
                    for(++i;i<ws.size();++i) ws[j++]=ws[i];
                    ws.resize(j); return false;
                }
            }
            ws.resize(j);
        }
        return true;
    }
    bool insert(vector<int> a,bool islearned){
        uint64_t k=islearned?key(a):0;
        size_t j=0;
        for(int x:a){
            if(val[x]>0)return true;
            if(val[x]==0)a[j++]=x;
        }
        a.resize(j);
        if(!j)return false;
        if(j==1){
            auto q=trail.size();
            return put(a[0]) && prop(q);
        }
        int id=clauses.size();
        watches[a[0]].push_back({id,a[1]});
        watches[a[1]].push_back({id,a[0]});
        clauses.push_back(move(a));
        if(islearned) learned.emplace(k,id);
        return true;
    }
    void erase(const vector<int>& a){
        auto it=learned.find(key(a));
        if(it!=learned.end()){
            vector<int>().swap(clauses[it->second]);
            learned.erase(it);
        }
    }
    bool rup(const vector<int>& a){
        size_t base=trail.size();
        bool consistent=true;
        for(int x:a)if(!put(x^1)){consistent=false;break;}
        if(consistent) consistent=prop(base);
        while(trail.size()>base){
            int x=trail.back(); trail.pop_back(); val[x]=val[x^1]=0;
        }
        return !consistent;
    }
};
static const int END=-2000000000, DEL=END+1;
int token(){
    int c;
    do {c=getchar_unlocked();} while(c!=EOF && c<=32);
    if(c==EOF)return END;
    if(c=='d')return DEL;
    bool neg=c=='-'; if(neg)c=getchar_unlocked();
    if(c<'0'||c>'9')throw runtime_error("invalid proof token");
    int v=0;
    do{v=10*v+(c-'0'); c=getchar_unlocked();}while(c>='0' && c<='9');
    if(c!=EOF && c>32)throw runtime_error("invalid token boundary");
    return neg?-v:v;
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    ifstream in(argv[1]);
    string p,cnf; int n,m;
    if(!(in>>p>>cnf>>n>>m)||p!="p"||cnf!="cnf")return 2;
    DB db(n);
    for(int i=0;i<m;i++){
        vector<int>a;
        int x;
        while(in>>x && x)a.push_back(db.lit(x));
        if(!in)return 2;
        if(!db.insert(move(a),false)){cout<<"VERIFIED input unit conflict\n";return 0;}
    }
    long long adds=0,dels=0;
    for(;;){
        int x=token();
        if(x==END){cerr<<"no derived contradiction\n";return 3;}
        bool del=x==DEL; if(del)x=token();
        vector<int>a;
        for(;x;x=token())a.push_back(db.lit(x));
        if(del){++dels;db.erase(a);continue;}
        if(!db.rup(a)){cerr<<"non-RUP addition "<<(adds+1)<<"\n";return 4;}
        if(a.empty()){cout<<"VERIFIED empty clause after "<<adds<<" nonempty RUP additions and "<<dels<<" deletions\n";return 0;}
        ++adds;
        if(!db.insert(move(a),true)){
            cout<<"VERIFIED root unit conflict after "<<adds<<" nonempty RUP additions and "<<dels<<" deletions\n";return 0;
        }
    }
}
'''

with TemporaryDirectory(prefix="mc5-ap7-") as tmp:
    root = Path(tmp)
    exe = root / "rup"
    cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if cxx:
        subprocess.run([cxx,"-O3","-std=c++17","-x","c++","-","-o",str(exe)],
                       input=cpp,text=True,check=True)
    def run(sizes):
        tag = "-".join(map(str,sizes))
        F,nv,red = build(sizes)
        cnf = root / (tag+".cnf")
        with cnf.open("wb") as out:
            out.write(f"p cnf {nv} {len(F)}\n".encode())
            for cl in F:
                out.write((" ".join(map(str,cl))+" 0\n").encode())
        ch = sha256(cnf.read_bytes()).hexdigest()
        print("CNF", tag, nv, len(F), red, ch, flush=True)
        if sizes == (9,9,9):
            assert ch == "347b058af2165a8ba646259ebea06716b74c017454f48fab4d02f41ab9407e84"
        t = monotonic()
        proof = root / (tag+".drup")
        with Glucose4(bootstrap_with=F, with_proof=True) as s:
            sat = s.solve()
            print(tag, "SAT" if sat else "UNSAT", s.accum_stats(),
                  "solve seconds", round(monotonic()-t,2), flush=True)
            if sat:
                verify_model(s.get_model(), sizes)
                return None
            with proof.open("wb") as out:
                stream = getattr(s,"prfile",None)
                if stream is not None:
                    stream.seek(0)
                    shutil.copyfileobj(stream,out,1<<20)
                else:
                    for step in s.get_proof():
                        out.write((step+"\n").encode())
        with proof.open("rb") as f:
            from hashlib import file_digest
            ph = file_digest(f,"sha256").hexdigest()
        print("DRUP", tag, proof.stat().st_size, "bytes", ph, flush=True)
        return tag,cnf,proof
    def check(job):
        if job is None: return
        tag,cnf,proof = job
        if not cxx:
            print("No C++ compiler; proof not checked:",tag,flush=True)
            return
        t = monotonic()
        with proof.open("rb") as f:
            r = subprocess.run([str(exe),str(cnf)],stdin=f,capture_output=True,text=True)
        print("CHECK",tag,"exit",r.returncode,r.stdout.strip(),r.stderr.strip(),
              "seconds",round(monotonic()-t,2),flush=True)

    jobs = [run(s) for s in [(8,10,9),(10,8,9)]]
    for job in jobs:
        check(job)
    # Replay the identical balanced instance because the previous scratch file expired.
    check(run((9,9,9)))
```
