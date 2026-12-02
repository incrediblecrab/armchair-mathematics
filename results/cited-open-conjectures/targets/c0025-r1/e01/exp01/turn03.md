```python
import subprocess
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def perm(*cycles):
    p = list(range(24))
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            p[i-1] = j-1
    return Permutation(p)

a = perm(tuple(range(1, 24)))
b = perm((3,17,10,7,9), (4,13,14,19,5), (8,18,11,12,23), (15,20,22,21,16))
M23 = PermutationGroup([a, b])
groups = {"M23": M23, "M22": M23.stabilizer(0)}
assert [int(g.order()) for g in groups.values()] == [10200960, 443520]

# Enumerate each Mathieu group once via a stabilizer chain. Partition it
# into actual conjugacy classes by BFS under conjugation by its generators.
# The images of a base give a collision-free key, not a probabilistic hash.
cpp = r'''
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using P = array<unsigned char,24>;
vector<int> base;
vector<vector<P>> tr;
vector<P> gen, invgen;
vector<uint64_t> seen;
uint64_t total=0, enumerated=0;
P readp(){ P p; for(auto &x:p){int y; cin>>y; x=y;} return p; }
bool mark(const P& p){
    uint32_t used=0; uint64_t k=0;
    for(unsigned i=0;i<base.size();++i){
        unsigned x=p[base[i]], bit=1u<<x;
        k=k*(24-i)+x-__builtin_popcount(used&(bit-1)); used|=bit;
    }
    uint64_t bit=uint64_t(1)<<(k%64), &w=seen[k/64];
    if(w&bit) return false;
    w|=bit; return true;
}
void visit(const P& p){
    ++enumerated;
    if(!mark(p)) return;
    vector<P> q{p};
    for(size_t j=0;j<q.size();++j){
        P h=q[j];
        for(size_t s=0;s<gen.size();++s){
            P y;
            for(int i=0;i<24;++i) y[i]=gen[s][h[invgen[s][i]]];
            if(mark(y)) q.push_back(y);
        }
    }
    total+=q.size();
    cout<<q.size();
    for(auto x:p) cout<<" "<<int(x);
    cout<<"\n";
}
void walk(unsigned d,const P& prefix){
    if(d==tr.size()){visit(prefix); return;}
    for(const P& t:tr[d]){
        P u; for(int i=0;i<24;++i) u[i]=prefix[t[i]];
        walk(d+1,u);
    }
}
int main(){
    int s,k; cin>>s>>k;
    for(int j=0;j<s;++j){
        P p=readp(),v; for(int i=0;i<24;++i)v[p[i]]=i;
        gen.push_back(p); invgen.push_back(v);
    }
    uint64_t universe=1,order=1;
    for(int i=0;i<k;++i){
        int pt,n;cin>>pt>>n; base.push_back(pt);
        universe*=24-i; order*=n; tr.emplace_back();
        for(int j=0;j<n;++j) tr.back().push_back(readp());
    }
    seen.resize((universe+63)/64);
    P id; for(int i=0;i<24;++i)id[i]=i;
    walk(0,id);
    assert(total==order && enumerated==order);
}
'''
def classes(G, exe):
    red = PermutationGroup([Permutation(list(range(24)))])
    gens = []
    for p in G.generators:
        if not red.contains(p):
            gens.append(p)
            red = PermutationGroup(gens)
    assert red.order() == G.order()
    chain = []
    K = G
    while K.order() > 1:
        orb = max(K.orbits(), key=len)
        pt = min(orb)
        chain.append((pt, K.orbit_transversal(pt)))
        K = K.stabilizer(pt)
    assert len(chain) <= 6, len(chain)
    line = lambda p: " ".join(map(str, p.array_form))
    data = [f"{len(gens)} {len(chain)}", *map(line, gens)]
    for pt, ts in chain:
        data.extend([f"{pt} {len(ts)}", *map(line, ts)])
    out = subprocess.run([exe], input="\n".join(data), text=True, capture_output=True,
                         check=True, timeout=100).stdout
    rows = [list(map(int, row.split())) for row in out.splitlines()]
    assert sum(r[0] for r in rows) == G.order()
    return [(r[0], tuple(r[1:])) for r in rows]

with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"census")
    subprocess.run(["c++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=cpp, text=True, check=True)
    cls = {name: classes(g, exe) for name, g in groups.items()}
print("Mathieu class counts:", {s: len(t) for s,t in cls.items()}, flush=True)

poly = sum(1<<j for j in (0,2,4,5,6,10,11))
code = [0]
for j in range(12):
    row = (poly<<j) | (1<<23)
    code += [c^row for c in code]
C = np.array([[(c>>i)&1 for i in range(24)] for c in code], dtype=np.int8)
signs = 1-2*C
def signrows(n, parity):
    return np.array([[1-2*((s>>i)&1) for i in range(n)] for s in range(1<<n)
                     if s.bit_count()%2 == parity], dtype=np.int8)
even8, odd8, even12 = signrows(8,0), signrows(8,1), signrows(12,0)
octads = [np.flatnonzero(m) for m in C[C.sum(axis=1)==8]]
dodecads = [np.flatnonzero(m) for m in C[C.sum(axis=1)==12]]
def short4():
    for i,j in combinations(range(24),2):
        W=np.zeros((4,24),np.int8)
        W[:,i]=[4,4,-4,-4]; W[:,j]=[4,-4,4,-4]
        yield W
    for o in octads:
        W=np.zeros((128,24),np.int8); W[:,o]=2*even8
        yield W
    for i in range(24):
        v=np.ones(24,np.int8); v[i]=-3
        yield signs*v
def short6():
    for o in octads:
        W=np.zeros((256,24),np.int8)
        W[:128,o]=2*odd8; W[128:,o]=2*odd8
        for i in sorted(set(range(24))-set(o)):
            W[:128,i]=4; W[128:,i]=-4
            yield W
            W[:,i]=0
    for d in dodecads:
        W=np.zeros((2048,24),np.int8); W[:,d]=2*even12
        yield W
    for i in range(24):
        v=np.ones(24,np.int8); v[i]=5
        yield signs*v
    for t in combinations(range(24),3):
        v=np.ones(24,np.int8); v[list(t)]=-3
        yield signs*v

v=np.ones(24,np.int8); v[23]=5
v1=np.ones(24,np.int8); v1[0]=5
x=np.ones(24,np.int8); x[0]=-3
w=np.ones(24,np.int8); w[23]=-3
cases={"Co3":("M23",495766656000),"HS":("M22",44352000),
       "McL":("M22",898128000),"Co2":("M23",42305421312000)}

def constraints(p):
    used=set(); eq=[]
    for i in range(24):
        if i not in used:
            j=i; used.add(j)
            while p[j]!=i:
                eq.append((i,p[j])); j=p[j]; used.add(j)
    return eq

tests={g:[constraints(p) for _,p in cls[h]] for g,(h,_) in cases.items()}
fixed={g:[0]*len(tests[g]) for g in cases}
buf={g:[] for g in cases}
length=Counter()
def flush(g):
    if not buf[g]: return
    T=np.ascontiguousarray(np.concatenate(buf[g]).T)
    for k,eq in enumerate(tests[g]):
        if not eq:
            fixed[g][k]+=T.shape[1]; continue
        i,j=eq[0]; mask=(T[i]==T[j])
        for i,j in eq[1:]:
            mask &= (T[i]==T[j])
        fixed[g][k]+=int(mask.sum())
    buf[g].clear(); length[g]=0
def collect(g,U):
    if len(U):
        buf[g].append(U); length[g]+=len(U)
        if length[g]>=65536: flush(g)
def report(g):
    flush(g)
    h,n=cases[g]; m=int(groups[h].order()); cc=cls[h]; F=fixed[g]
    assert all(f>0 for f in F)
    assert max(F)==n//m and F[next(i for i,(_,p) in enumerate(cc)
                                    if p==tuple(range(24)))]==n//m
    # Double-count (coset,element fixing it), giving each incidence
    # weight 1/fix(element). Every nonderangement then has total weight 1.
    delta=1-sum(Fraction(size,m*f) for (size,p),f in zip(cc,F))
    D=delta*n; assert D.denominator==1
    print(g,h,"degree",n//m,"|G|",n,"D",D,"delta",delta,
          "margin",325*D-89*n,flush=True)
    print("  (order in H, H-class size, fixed cosets):",
          sorted((int(Permutation(p).order()),s,f) for (s,p),f in zip(cc,F)),flush=True)

mass=0
for W in short4():
    mass+=len(W)
    U=W[W@v==8]
    collect("Co3",U); collect("HS",U[U@v1==24]); collect("McL",U[U@x==16])
assert mass==196560
for g in ("HS","McL","Co3"): report(g)
mass=0
for W in short6():
    mass+=len(W); collect("Co2",W[W@w==8])
assert mass==16773120, mass
report("Co2")
```
