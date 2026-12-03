```python
import ctypes
import math
import random
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict, deque
from pathlib import Path

import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Exact transporter in a stabilizer chain. At level i, r is the target
# conjugated back by the chosen transversal prefix. All remaining maps
# preserve every orbit of the ith basic stabilizer.
cpp = r'''
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
using namespace std;
constexpr int M=300;
using P=array<short,M>;
int n,L,base_[M]; unsigned char adj[M][M];
P orb[M],source,wit;
vector<int> fixed_[M];
struct Tr {P t,inv;};
vector<Tr> tr[M];
extern "C" void setup(int N,int l,const int* a) {
 n=N; L=l;
 for(int i=0;i<=L;i++){tr[i].clear();fixed_[i].clear();}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)adj[i][j]=a[i*n+j];
}
extern "C" void level(int i,int b,const int* o,int nt,const int* ts) {
 base_[i]=b; int cnt[M]={};
 for(int x=0;x<n;x++){orb[i][x]=o[x];cnt[o[x]]++;}
 for(int x=0;x<n;x++)if(cnt[o[x]]==1)fixed_[i].push_back(x);
 for(int j=0;j<nt;j++){
  Tr t; for(int x=0;x<n;x++){int y=ts[j*n+x];t.t[x]=y;t.inv[y]=x;}
  tr[i].push_back(t);
 }
}
uint64_t dfs(int i,const P& r,bool first){
 if(i==L || first){
  bool eq=equal(source.begin(),source.begin()+n,r.begin());
  if(eq && first){for(int x=0;x<n;x++)wit[x]=x;return 1;}
  if(i==L)return eq;
 }
 for(int x:fixed_[i])if(orb[i][source[x]]!=orb[i][r[x]])return 0;
 uint64_t ans=0; int b=base_[i];
 for(const auto& t:tr[i]){
  int y=t.t[b],v=y,u=b; bool ok=true;
  do{
   if(orb[i+1][u]!=orb[i+1][t.inv[v]] || adj[b][u]!=adj[y][v]){
    ok=false;break;
   }
   u=source[u];v=r[v];
  }while(u!=b && v!=y);
  if(!ok || u!=b || v!=y)continue;
  P rr;
  for(int x=0;x<n;x++)rr[x]=t.inv[r[t.t[x]]];
  auto h=dfs(i+1,rr,first);
  if(h && first){for(int x=0;x<n;x++)wit[x]=t.t[wit[x]];return 1;}
  ans+=h;
 }
 return ans;
}
extern "C" uint64_t query(const int* c,const int* d,int first,int* w){
 P r;for(int x=0;x<n;x++){source[x]=c[x];r[x]=d[x];}
 auto h=dfs(0,r,first);
 if(first && h)for(int x=0;x<n;x++)w[x]=wit[x];
 return h;
}
'''
tmp = tempfile.TemporaryDirectory()
libpath = str(Path(tmp.name) / "trans.so")
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "no local C++ compiler for the exact transporter kernel"
subprocess.run([cc, "-O3", "-shared", "-fPIC", "-std=c++17", "-x", "c++",
                "-", "-o", libpath], input=cpp, text=True, check=True)
lib = ctypes.CDLL(libpath)
ip = ctypes.POINTER(ctypes.c_int)
ci = ctypes.c_int
lib.setup.argtypes = [ci, ci, ip]
lib.level.argtypes = [ci, ci, ip, ci, ip]
lib.query.argtypes = [ip, ip, ci, ip]
lib.query.restype = ctypes.c_uint64

def arr(x):
    return np.ascontiguousarray(x, dtype=np.int32)

def ptr(x):
    return x.ctypes.data_as(ip)

words = [0]
for i in range(12):
    words += [x ^ (0xAE3 << i) for x in words]
heptads = sorted(x for x in words if x.bit_count() == 7)
through = [x for x in heptads if x & 1]
away = [x for x in heptads if not x & 1]
assert (len(through), len(away)) == (77, 176)

def graph(name):
    pts = [1 << i for i in range(1, 23)]
    if name == "HS":
        vertices = [(0, 0)] + [(1, x) for x in pts] + [(2, x) for x in through]
        def edge(i, x, j, y):
            if i == 0: return j == 1
            if i == 1: return j == 2 and bool(x & y)
            return (x & y) == 1
    else:
        vertices = [(1, x) for x in pts] + [(2, x) for x in through] + [(3, x) for x in away]
        def edge(i, x, j, y):
            if i == 1:
                return (j == 2 and not x & y) or (j == 3 and bool(x & y))
            return (x & y).bit_count() == (1 if i == j else 3)
    A = [0] * len(vertices)
    for v, (j, y) in enumerate(vertices):
        for u, (i, x) in enumerate(vertices[:v]):
            if edge(i, x, j, y):
                A[u] |= 1 << v
                A[v] |= 1 << u
    return A

def automorphism(A, rng):
    n = len(A)
    def search(cells, fixed):
        if not cells:
            g = [0] * n
            for a, b in fixed: g[a] = b
            if all(((A[a] >> c) ^ (A[b] >> d)) & 1 == 0
                   for a, b in fixed for c, d in fixed): return g
            return None
        idx = min(range(len(cells)), key=lambda j: cells[j][0].bit_count())
        ss, t = cells[idx]
        a = (ss & -ss).bit_length() - 1
        choices = []
        while t:
            bit = t & -t
            t ^= bit
            choices.append(bit.bit_length() - 1)
        rng.shuffle(choices)
        for b in choices:
            ss, tt = cells[idx]
            rest = cells[:idx] + cells[idx+1:]
            if ss != 1 << a: rest.append((ss ^ (1 << a), tt ^ (1 << b)))
            queue, added = [(a, b)], []
            while queue:
                x, y = queue.pop()
                if any(((A[x] >> u) ^ (A[y] >> v)) & 1 for u, v in added): break
                added.append((x, y))
                new = []
                for s0, t0 in rest:
                    s1, t1 = s0 & A[x], t0 & A[y]
                    if s1.bit_count() != t1.bit_count(): break
                    for l, r in ((s1, t1), (s0 ^ s1, t0 ^ t1)):
                        if not l: continue
                        if l & (l-1): new.append((l, r))
                        else: queue.append((l.bit_length()-1, r.bit_length()-1))
                else:
                    rest = new
                    continue
                break
            else:
                g = search(rest, fixed + added)
                if g is not None: return g
        return None
    return search([((1 << n)-1, (1 << n)-1)], [])

def scan(name, size):
    A = graph(name)
    n = len(A)
    mat = arr([[(a >> j) & 1 for j in range(n)] for a in A])
    rng = random.Random(622)
    gens = []
    for _ in range(16):
        p = Permutation(automorphism(A, rng))
        if gens and G.contains(p): continue
        gens.append(p)
        G = PermutationGroup(gens)
        if G.order() == 2*size: break
    T = PermutationGroup(gens[:2])
    assert len(gens) == 3 and T.order() == size and G.order() == 2*size
    base = T.base
    lib.setup(n, len(base), ptr(mat))
    for i, (b, S, trans) in enumerate(zip(base, T.basic_stabilizers, T.basic_transversals)):
        o = arr(range(n))
        for orbit in S.orbits():
            for x in orbit: o[x] = min(orbit)
        ts = arr([t.array_form for y,t in sorted(trans.items())])
        assert all(t.array_form[b] == y for y,t in trans.items())
        lib.level(i, b, ptr(o), len(ts), ptr(ts))
    identity = arr(range(n))
    w = identity.copy()
    lib.level(len(base), 0, ptr(identity), 0, ptr(identity))
    def query(c, d, first):
        return lib.query(ptr(c), ptr(d), first, ptr(w))
    # Labels in words: a,b,t are the three printed turn-1 generators;
    # A,B,T denote inverses. Append letters by right array composition p <- p[g].
    alphabet = "ab t".replace(" ", "")
    maps = {s:arr(g.array_form) for s,g in zip(alphabet,gens)}
    maps.update({s.upper():arr(np.argsort(g)) for s,g in list(maps.items())})
    buckets = defaultdict(list)
    mass, counts, pending = [1, 0], [1, 0], []
    def classify(c, outer, label, expand):
        if np.array_equal(c, identity): return
        cycs = []
        seen = set()
        for x in range(n):
            if x in seen: continue
            cyc = []
            while x not in seen:
                seen.add(x); cyc.append(x); x = int(c[x])
            cycs.append(cyc)
        order = math.lcm(*(len(s) for s in cycs))
        key = (outer, tuple(sorted(Counter(len(s) for s in cycs).items())))
        reps = buckets[key]
        if any(query(c, d, 1) for d in reps): return
        z = query(c, c, 0)
        assert z and size % z == 0
        reps.append(c.copy())
        counts[outer] += 1
        mass[outer] += size // z
        assert mass[outer] <= size
        powers = [identity, c]
        for k in range(2, order): powers.append(powers[-1][c])
        assert np.array_equal(powers[-1][c], identity)
        composite = any(order % j == 0 for j in range(2, math.isqrt(order)+1))
        if composite:
            units = []
            for k in range(2, order):
                if math.gcd(k,order) != 1: continue
                if query(c, powers[k], 1):
                    assert np.array_equal(w[c], powers[k][w])
                    assert T.contains(Permutation(w.tolist()))
                    units.append(k)
            print("CLASS", name, ("out" if outer else "in"), "rep", label,
                  "ord", order, "central_T", z, "size", size//z,
                  "nonidentity_fused_units", units, flush=True)
            if not units: pending.append((outer,label,order,z))
        if expand:
            for k in range(2, order):
                classify(powers[k], (k*outer)%2, "("+label+")^"+str(k), False)
    print("BEGIN_MASS_CERT", name, "base", base, flush=True)
    for it in range(10000):
        if mass == [size,size]: break
        label = "".join(rng.choices("abABtT", k=rng.randrange(4,28)))
        c = identity
        for ch in label: c = c[maps[ch]]
        outer = sum(ch.lower()=="t" for ch in label)%2
        classify(c, outer, label, True)
        if it in (100, 500, 2000): print("MASS_PROGRESS", name, it, mass, counts, flush=True)
    print("MASS_CERT", name, mass, "expected", [size,size], "classes", counts,
          "unit_screen_survivors", pending, flush=True)

for name, size in (("HS",44352000), ("McL",898128000)):
    scan(name, size)
tmp.cleanup()
```
