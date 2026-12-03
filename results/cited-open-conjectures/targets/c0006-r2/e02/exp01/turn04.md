```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import ctypes
import hashlib
import os
import shutil
import subprocess
from pysat.solvers import Cadical195, Glucose4

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap7-certified-"))
print("artifact directory:", out, flush=True)
V = range(1, 22)
edges = list(combinations(V, 2))
x = {e: n for n, e in enumerate(edges, 1)}
seed = {e for e in edges if e[1]-e[0] <= 6}
phase = [n if e in seed else -n for e, n in x.items()]
compact = []
extension = []
D = {}
gate = {}

def new(b):
    n = len(phase) + 1
    phase.append(n if b else -n)
    return n

def neg(v):
    return not v if type(v) is bool else -v

def pref(v):
    return v if type(v) is bool else phase[v-1] > 0

def clean(*vs):
    return None if any(v is True for v in vs) else [v for v in vs if v is not False]

for i,j in edges:
    if j == i+1 or (i,j) == (1,21):
        continue
    y = new(any((i,z) not in seed and (z,j) not in seed for z in range(i+1,j)))
    plus, minus = [], []
    for z in V:
        if z in (i,j):
            continue
        a, b = x[tuple(sorted((i,z)))], x[tuple(sorted((j,z)))]
        inside = i < z < j
        k = y if inside else -y
        compact.append([a,b,k])
        (plus if inside else minus).append([k,a,b])
    extension.extend(plus + minus)

cycles = [[x[a,b],x[b,c],x[c,d],x[a,d]] for a,b,c,d in combinations(V,4)]
compact.extend(cycles)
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
                compact.append([-b,-h])
            else:
                y = D[t,i,j] = new(pref(p) or (pref(b) and pref(h)))
                gate[y] = p,b,h
                for c in (clean(neg(p),y), clean(-b,neg(h),y),
                          clean(-y,p,b), clean(-y,p,h)):
                    if c is not None:
                        compact.append(c)
                        extension.append(sorted(c,key=lambda l: abs(l)!=y))

def dimacs(path, nv, rows):
    with path.open("w") as f:
        f.write(f"p cnf {nv} {len(rows)}\n")
        for c in rows:
            f.write(" ".join(map(str,c))+" 0\n")

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

fc = out/"compact.cnf"
dimacs(fc,len(phase),compact)
assert sha(fc) == "3e00216d0c0e6afd027467c7475f3565ff91e2f035123a802303e0b7286682b7"
raw = out/"cadical.drat"
with Cadical195(bootstrap_with=compact, with_proof=True) as s:
    s.set_phases(phase)
    result = None
    while result is None and monotonic()-start < 140:
        s.conf_budget(30000)
        result = s.solve_limited()
    assert result is False, result
    pf = os.fdopen(os.dup(s.prfile.fileno()),"rb")
# The C proof writer and the Python file object can have separate buffers.
ctypes.CDLL(None).fflush(None)
with pf, raw.open("wb") as f:
    pf.seek(0)
    shutil.copyfileobj(pf,f)
print("native trace bytes, sha256:", raw.stat().st_size, sha(raw), flush=True)

src = out/"check.cpp"
src.write_text(r'''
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
using C=vector<int>;
void need(bool x,const char* s){if(!x)throw runtime_error(s);}
struct H{size_t operator()(const C& c)const{uint64_t h=1469598103934665603ULL;
    for(int l:c)h=(h^l)*1099511628211ULL;return h;}};
struct Entry{C c;bool live;};
int enc(int l){return abs(l)*2+(l<0);}
int dec(int l){return l&1?-(l/2):l/2;}
struct DB{
    vector<Entry>d;unordered_map<C,vector<int>,H> ids;
    vector<vector<int>> w,occ;vector<int> units,trail;vector<signed char> val;
    long long rupN=0,ratN=0,delN=0,missing=0;
    int empty=0;
    void grow(int l){need(l>=2&&l<10000000,"bad literal");size_t n=(l|1)+1;
        if(n>val.size()){val.resize(n);w.resize(n);occ.resize(n);}}
    static C key(C c){sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());return c;}
    void add(C c){c=key(move(c));int id=d.size();ids[c].push_back(id);
        for(int l:c)occ[l].push_back(id);
        if(c.empty())++empty;else if(c.size()==1)units.push_back(id);
        else{w[c[0]].push_back(id);w[c[1]].push_back(id);}
        d.push_back({move(c),true});}
    void del(const C&c){auto it=ids.find(key(c));if(it==ids.end()){++missing;return;}
        int id=it->second.back();it->second.pop_back();if(it->second.empty())ids.erase(it);
        if(d[id].c.empty())--empty;d[id].live=false;C().swap(d[id].c);++delN;}
    bool setlit(int l){if(val[l])return val[l]>0;
        val[l]=1;val[l^1]=-1;trail.push_back(l);return true;}
    bool rup(const C& c){
        for(int l:trail)val[l]=val[l^1]=0;trail.clear();
        if(empty)return true;
        for(int l:c)if(!setlit(l^1))return true;
        for(int id:units)if(d[id].live&&!setlit(d[id].c[0]))return true;
        for(size_t q=0;q<trail.size();++q){
            int bad=trail[q]^1;auto&list=w[bad];
            for(size_t i=0;i<list.size();){
                int id=list[i];
                if(!d[id].live){list[i]=list.back();list.pop_back();continue;}
                C& z=d[id].c;if(z[0]!=bad)swap(z[0],z[1]);need(z[0]==bad,"broken watch");
                if(val[z[1]]>0){++i;continue;}
                size_t k=2;while(k<z.size()&&val[z[k]]<0)++k;
                if(k<z.size()){swap(z[0],z[k]);w[z[0]].push_back(id);
                    list[i]=list.back();list.pop_back();}
                else{if(!setlit(z[1]))return true;++i;}
            }
        }return false;
    }
    bool justify(const C&c){
        if(rup(c)){++rupN;return true;}if(c.empty())return false;
        int p=c[0];for(int id:occ[p^1])if(d[id].live){
            C r;for(int l:c)if(l!=p)r.push_back(l);
            for(int l:d[id].c)if(l!=(p^1))r.push_back(l);
            if(!rup(r))return false;
        }++ratN;return true;
    }
    void residual(const char* path){ofstream o(path);size_t n=0;
        for(auto&e:d)n+=e.live;o<<"p cnf "<<val.size()/2-1<<" "<<n<<"\n";
        for(auto&e:d)if(e.live){for(int l:e.c)o<<dec(l)<<" ";o<<"0\n";}}
};
struct File{FILE*f;File(const char*p,const char*m):f(fopen(p,m)){need(f!=nullptr,"open failed");}
    ~File(){fclose(f);}};
int main(int argc,char**argv){try{
    // CNF binary-DRAT [residual-CNF]. A truncated record is never accepted.
    need(argc==3||argc==4,"arguments");DB s;ifstream f(argv[1]);string a,b;
    int nv,nc;need(bool(f>>a>>b>>nv>>nc)&&a=="p"&&b=="cnf","header");s.grow(2*nv+1);
    for(int i=0;i<nc;++i){C c;int l;
        do{need(bool(f>>l)&&l>=-nv&&l<=nv,"CNF literal");if(l)c.push_back(enc(l));}while(l);
        s.add(move(c));}need(!(f>>a),"CNF extra");
    File in(argv[2],"rb");long long good=0,steps=0;
    while(true){
        int op=fgetc(in.f);if(op==EOF)break;need(op=='a'||op=='d',"binary opcode");
        C c;bool complete=false;
        for(;;){int b=fgetc(in.f);if(b==EOF)break;
            if(!b){complete=true;break;}
            uint64_t v=0;int shift=0;
            for(;;){v|=uint64_t(b&127)<<shift;if(!(b&128))break;
                shift+=7;need(shift<32,"bad varint");b=fgetc(in.f);if(b==EOF)break;}
            if(b==EOF)break;need(v>=2&&v<10000000,"bad proof variable");
            s.grow(int(v));c.push_back(int(v));
        }
        if(!complete)break;
        ++steps;
        if(op=='d')s.del(c);
        else{if(!s.justify(c)){cerr<<"invalid step "<<steps<<"\n";return 1;}
            if(c.empty()){cout<<"VERIFIED empty; steps="<<steps<<" RUP="<<s.rupN
                <<" RAT="<<s.ratN<<" deletions="<<s.delN<<" absent="<<s.missing<<endl;return 0;}
            s.add(move(c));}
        good=ftell(in.f);
    }
    cout<<"valid prefix bytes "<<good<<" steps "<<steps<<endl;
    if(argc==4){s.residual(argv[3]);ofstream g(string(argv[3])+".offset");g<<good;}
    return 3;
}catch(const exception&e){cerr<<e.what()<<endl;return 2;}}
''')
exe = out/"check"
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(src),
                "-o",str(exe)],check=True)

def check(cnf, trace, residual=None):
    cmd = [str(exe),str(cnf),str(trace)]
    if residual is not None:
        cmd.append(str(residual))
    return subprocess.run(cmd, timeout=max(1,285-(monotonic()-start))).returncode

def varint(v):
    a=bytearray()
    while v>=128:
        a.append(128+(v&127))
        v >>= 7
    a.append(v)
    return bytes(a)

cache = {v:varint(2*abs(v)+(v<0)) for v in range(-len(phase),len(phase)+1) if v}
def record(f, op, c):
    f.write(op + b"".join(cache[v] for v in c) + b"\0")

residual = out/"residual.cnf"
rc = check(fc,raw,residual)
if rc == 3:
    # Continue only from the last fully parsed and independently justified step.
    off = int(Path(str(residual)+".offset").read_text())
    repaired = out/"compact-complete.drat"
    with raw.open("rb") as f, repaired.open("wb") as g:
        g.write(f.read(off))
        g.write(b"a\0")
    rc = check(fc,repaired)
    if rc != 0:
        from pysat.formula import CNF
        residual_cnf = CNF(from_file=str(residual))
        with Glucose4(bootstrap_with=residual_cnf.clauses,with_proof=True) as tail:
            assert tail.solve() is False
            ctypes.CDLL(None).fflush(None)
            lines = tail.get_proof()
        with raw.open("rb") as f, repaired.open("wb") as g:
            g.write(f.read(off))
            for line in lines:
                words = line.split()
                if not words:
                    continue
                op = b"d" if words[0]=="d" else b"a"
                lits = list(map(int,words[1:] if op==b"d" else words))
                assert lits[-1]==0
                record(g,op,lits[:-1])
            g.write(b"a\0")
        assert check(fc,repaired) == 0
    raw = repaired
else:
    assert rc == 0
print("CHECKED compact proof:", raw, sha(raw), flush=True)

# Lift the certificate to the original 210-variable, all-subsets CNF.
paths = [[-x[a,g],-x[b,g],-x[b,f],-x[c,f],-x[c,e],-x[d,e]]
         for a,b,c,d,e,f,g in combinations(V,7)]
original = out/"original.cnf"
dimacs(original,210,cycles+paths)
combined = out/"original.drat"
with combined.open("wb") as f:
    for c in extension:
        record(f,b"a",c)
    def lift(prefix, y):
        # A partial blue zigzag cannot be followed by the suffix encoded by y.
        # At h=True this is an original 7-subset clause, not a new axiom.
        p,b,h = gate[y]
        if p is not False:
            lift(prefix,p)
        if h is not True:
            lift(prefix+[-b],h)
        record(f,b"a",prefix+[-y])
        if p is not False:
            record(f,b"d",prefix+[-p])
        if h is not True:
            record(f,b"d",prefix+[-b,-h])
    for i,j in edges:
        if j-i>=6:
            lift([-x[i,j]],D[5,i+1,j])
    for c in paths:
        record(f,b"d",c)
    with raw.open("rb") as r:
        shutil.copyfileobj(r,f)
print("original CNF:", original, "clauses:", len(cycles), "+",len(paths),
      "sha256:",sha(original), flush=True)
print("original proof:",combined,"bytes:",combined.stat().st_size,
      "sha256:",sha(combined),flush=True)
assert check(original,combined)==0
print("CHECKED original all-subsets refutation; elapsed:", round(monotonic()-start,2))
```
