```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from itertools import product
from fractions import Fraction
import numpy as np

def local_actions():
    path = Path("suz_local_actions.npz")
    if path.exists():
        with np.load(path, allow_pickle=False) as z:
            return tuple(z[k].astype(np.int32) for k in ("A", "P", "L"))

    # Deterministic reconstruction of turn 2, including its successful pair.
    M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
    V = np.array(list(product(range(4), repeat=6)), dtype=np.uint8)
    w = 4**np.arange(5,-1,-1)
    def canon(v):
        return np.minimum.reduce([M[t,v] @ w for t in (1,2,3)])
    c = np.unique(canon(V[1:]))
    V = V[c]
    def perm(v):
        return np.searchsorted(c, canon(v)).astype(np.int32)
    P = [perm(V[:,[1,2,0,4,5,3]])]
    for t in (1,2):
        v = V.copy()
        v[:,0] ^= M[t,V[:,1]]
        v[:,4] ^= M[t,V[:,3]]
        P.append(perm(v))
    P.append(perm(V[:,[3,4,5,0,1,2]]))
    v = V.copy()
    v[:,0] ^= V[:,3]
    v[:,4] ^= V[:,2]
    v[:,5] ^= V[:,1]
    P.append(perm(v))
    def induced(seed, size):
        rows = [np.sort(np.array(seed, dtype=np.int32))]
        ids = {rows[0].tobytes(): 0}
        out = [[] for _ in P]
        for row in rows:
            for i,g in enumerate(P):
                r = np.sort(g[row])
                key = r.tobytes()
                if key not in ids:
                    assert len(rows) < size
                    ids[key] = len(rows)
                    rows.append(r)
                out[i].append(ids[key])
        assert len(rows) == size
        return np.array(out, dtype=np.int32)
    line = perm(np.array([[a,0,0,0,b,0] for a,b in
                          [(1,t) for t in range(4)] + [(0,1)]], dtype=np.uint8))
    L = induced(line, 1365)
    rng = np.random.default_rng(20261202)
    pool = [P[i%5].copy() for i in range(24)]
    def draw():
        for _ in range(12):
            i,j = map(int,rng.choice(24, size=2, replace=False))
            pool[i] = pool[i][pool[j]]
        return pool[int(rng.integers(24))]
    for _ in range(80):
        draw()
    for _ in range(1200):
        a,b = draw(),draw()
    seen = set()
    for x in range(1365):
        if x in seen:
            continue
        orb = [x]
        seen.add(x)
        for i in orb:
            for j in (int(a[i]),int(b[i])):
                if j not in seen:
                    seen.add(j)
                    orb.append(j)
        if len(orb) == 525:
            return induced(orb,416), np.array(P), L
    raise AssertionError("failed to reconstruct the 525-set")

A,P,L = local_actions()

# The Suzuki graph has parameters (1782,416,100,96). A neighbor of
# the base vertex has 416-1-100 = 315 neighbors in the second sphere.
# Determine which parabolic action admits this invariant 315-set.
def fiber_orbits(Y):
    n = Y.shape[1]
    perms = [(a[:,None]*n + y).ravel() for a,y in zip(A,Y)]
    seen = np.zeros(416*n, dtype=bool)
    result = []
    for x in range(n):
        if seen[x]:
            continue
        before = int(seen[:n].sum())
        seen[x] = True
        front = np.array([x], dtype=np.int32)
        while front.size:
            nxt = []
            for g in perms:
                q = g[front]
                q = q[~seen[q]]
                seen[q] = True
                nxt.append(q)
            front = np.concatenate(nxt)
        result.append(int(seen[:n].sum()) - before)
    return sorted(result)

def admits315(sizes):
    bits = 1
    for s in sizes:
        bits |= bits << s
    return bool((bits >> 315) & 1)

op,ol = fiber_orbits(P),fiber_orbits(L)
print("J2 orbits on hexagon points and lines:", op, ol, flush=True)
assert admits315(op) != admits315(ol)
Y = P if admits315(op) else L
gens = np.concatenate([A,416+Y],axis=1)
n = gens.shape[1]
ident = np.arange(n,dtype=np.int32)
H = 251596800
G = 1782*H

# Every transversal consists of explicit words in the current subgroup.
# Random Schreier generators can only UNDER-generate a stabilizer.
# Thus obtaining |G2(4)| distinct products certifies completeness.
def chain(seed, samples):
    rng = np.random.default_rng(seed)
    gs = gens
    factors = []
    total = 1
    while len(gs):
        moved = np.flatnonzero(np.any(gs != ident, axis=0))
        if not len(moved):
            break
        base = 416 if not factors else int(moved[0])
        reps = [ident]
        points = [base]
        pos = {base:0}
        for j,x in enumerate(points):
            for g in gs:
                y = int(g[x])
                if y not in pos:
                    pos[y] = len(points)
                    points.append(y)
                    reps.append(g[reps[j]])
        R = np.array(reps,dtype=np.int32)
        total *= len(R)
        assert H % total == 0
        factors.append(R)
        if total == H:
            break
        inv = np.empty_like(R)
        inv[np.arange(len(R))[:,None],R] = ident
        new = {}
        for _ in range(samples):
            j = int(rng.integers(len(R)))
            g = gs[int(rng.integers(len(gs)))]
            k = pos[int(g[points[j]])]
            s = inv[k][g[R[j]]]
            assert s[base] == base
            if np.any(s != ident):
                new[s.tobytes()] = s
        gs = list(new.values())
        if gs:
            gs = np.array(gs)
    return factors,total

for attempt in range(4):
    T,total = chain(1782+attempt,32*(attempt+1))
    if total == H:
        break
assert total == H and len(T[0]) == 1365
print("Certified transversal lengths:", [len(r) for r in T], flush=True)

# For h = r*k with r in the first transversal, x is fixed precisely
# when k(x) = r^{-1}(x). Index the r's by (x,r^{-1}(x)) so each of
# the remaining 184320 products k gives all 1365 counts in one pass.
source = r'''
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using P = vector<uint16_t>;
int n;
vector<vector<P>> t;
vector<int> off;
P ids, cnt;
vector<uint64_t> hist;
void visit(int level,const P& k) {
    if (level != int(t.size())) {
        P child(n);
        for (const P& s:t[level]) {
            for (int x=0;x<n;++x) child[x]=k[s[x]];
            visit(level+1,child);
        }
        return;
    }
    fill(cnt.begin(),cnt.end(),1); // the base vertex itself
    for (int x=0;x<n;++x) {
        int b=x*n+k[x];
        for (int i=off[b];i<off[b+1];++i) ++cnt[ids[i]];
    }
    for (int f:cnt) ++hist[f];
}
int main(int argc,char** argv) {
    ifstream in(argv[1],ios::binary);
    in.exceptions(ios::failbit|ios::badbit);
    auto read32=[&](){int32_t v; in.read((char*)&v,4); return int(v);};
    n=read32();
    int levels=read32();
    t.resize(levels);
    for (auto& level:t) {
        int size=read32();
        level.assign(size,P(n));
        for(auto& p:level) in.read((char*)p.data(),2*n);
    }
    int z=t[0].size();
    off.assign(n*n+1,0);
    ids.resize(z*n);
    for (const P& r:t[0])
        for(int y=0;y<n;++y) ++off[int(r[y])*n+y+1];
    partial_sum(off.begin(),off.end(),off.begin());
    vector<int> at=off;
    for(int j=0;j<z;++j)
        for(int y=0;y<n;++y) ids[at[int(t[0][j][y])*n+y]++]=j;
    cnt.resize(z); hist.assign(n+2,0);
    P e(n); iota(e.begin(),e.end(),0);
    visit(1,e);
    for(int f=1;f<=n+1;++f) if(hist[f]) cout<<f<<" "<<hist[f]<<"\n";
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td)/"count")
    data = Path(td)/"transversals"
    run(["g++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
        input=source,text=True,check=True)
    with data.open("wb") as out:
        np.array([n,len(T)],dtype=np.int32).tofile(out)
        for r in T:
            np.array([len(r)],dtype=np.int32).tofile(out)
            r.astype(np.uint16).tofile(out)
    result = run([exe,str(data)],capture_output=True,text=True,check=True,timeout=210)
hist = dict(tuple(map(int,line.split())) for line in result.stdout.splitlines())
print("Stabilizer histogram (fixed vertices : elements):", sorted(hist.items()))
assert sum(hist.values()) == H and hist[1782] == 1
assert sum(f*m for f,m in hist.items()) == 3*H

# Double-count (vertex, element with exactly f fixed vertices fixing it).
global_hist = {}
for f,m in hist.items():
    count,rem = divmod(1782*m,f)
    assert rem == 0
    global_hist[f] = count
D = G - sum(global_hist.values())
assert 0 <= D < G
global_hist[0] = D
assert sum(f*m for f,m in global_hist.items()) == G
assert sum(f*f*m for f,m in global_hist.items()) == 3*G
print("Suz histogram:", sorted(global_hist.items()))
print("D =", D, "delta =", Fraction(D,G), "325D - 89|Suz| =", 325*D-89*G)
```
