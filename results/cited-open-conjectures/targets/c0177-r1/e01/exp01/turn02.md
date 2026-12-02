```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, subprocess, zlib
import networkx as nx
from pysat.solvers import Glucose3

# Enumerate connected cubic graphs in discovery order. When processing v,
# choose its remaining neighbours among already discovered, unprocessed
# vertices; all newly discovered neighbours receive consecutive fresh labels.
# Every connected graph admits such a labelling. To deduplicate exactly,
# mark every discovery-order labelling of each new representative.
source = r"""
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;

int n, a[16], q[16];
unsigned long long leaves = 0;
unordered_set<string> seen;

void put(string& s, int i, int mask) {
    s[2*i] = mask & 127;
    s[2*i+1] = mask >> 7;
}

void mark(int pos, int m, int used) {
    if (m == n) {
        int inv[16];
        for (int i=0; i<n; ++i) inv[q[i]]=i;
        string s(2*n, 0);
        for (int i=0; i<n; ++i) {
            int mask=0;
            for (int t=a[q[i]]; t; t&=t-1)
                mask |= 1 << inv[__builtin_ctz(t)];
            put(s,i,mask);
        }
        seen.insert(s);
        return;
    }
    assert(pos < m);
    int fresh=a[q[pos]] & ~used, x[3], k=0;
    for (int t=fresh; t; t&=t-1) x[k++]=__builtin_ctz(t);
    do {
        copy(x,x+k,q+m);
        mark(pos+1,m+k,used|fresh);
    } while (next_permutation(x,x+k));
}

void visit() {
    ++leaves;
    string s(2*n,0);
    for (int i=0; i<n; ++i) put(s,i,a[i]);
    if (seen.count(s)) return;
    for (int i=0; i<n; ++i) cout << a[i] << (i+1==n ? '\n' : ' ');
    for (int r=0; r<n; ++r) {
        q[0]=r;
        mark(0,1,1<<r);
    }
    assert(seen.count(s));
}

void toggle(int u, int v) { a[u]^=1<<v; a[v]^=1<<u; }
void generate(int v, int m);

void choose(int v, int m, int deficit, int options) {
    if (m+deficit <= n) {
        for (int j=m; j<m+deficit; ++j) toggle(v,j);
        generate(v+1,m+deficit);
        for (int j=m; j<m+deficit; ++j) toggle(v,j);
    }
    while (deficit && options) {
        int w=__builtin_ctz(options);
        options &= options-1;
        toggle(v,w);
        choose(v,m,deficit-1,options);
        toggle(v,w);
    }
}

void generate(int v, int m) {
    if (v==n) { visit(); return; }
    if (v==m) return;
    int options=0;
    for (int j=v+1; j<m; ++j)
        if (__builtin_popcount(a[j])<3) options |= 1<<j;
    choose(v,m,3-__builtin_popcount(a[v]),options);
}

int main(int argc, char** argv) {
    n=atoi(argv[1]);
    assert(n>=4 && n<=14);
    generate(0,1);
    assert(leaves==seen.size());
    cerr << leaves;
}
"""

def checked_rup(cnf, proof):
    db = list(cnf)
    kept = []
    for line in list(proof) + ["0"]:
        if line.startswith("d"):
            continue
        row = list(map(int, line.split()))
        assert row[-1] == 0
        clause = row[:-1]
        assigned = {-x for x in clause}
        conflict = any(-x in assigned for x in assigned)
        while not conflict:
            before = len(assigned)
            for c in db:
                if any(x in assigned for x in c):
                    continue
                remaining = [x for x in c if -x not in assigned]
                if not remaining:
                    conflict = True
                    break
                if len(remaining) == 1:
                    assigned.add(remaining[0])
            if len(assigned) == before:
                break
        assert conflict, ("not RUP", clause)
        kept.append(line)
        if not clause:
            return base64.b85encode(zlib.compress("\n".join(kept).encode())).decode()
        db.append(clause)
    raise AssertionError("no refutation")

def pinned(g, edge):
    n = len(g)
    h = g.copy()
    h.remove_edge(*edge)
    h.add_edges_from((u,n) for u in edge)
    dist = dict(nx.all_pairs_shortest_path_length(h))
    radii = (1,1,2,3)
    def var(v,k): return 4*v+k+1
    cnf = [[var(n,0)]]
    for v in range(n+1):
        row = [var(v,k) for k in range(4)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
    for u,v in combinations(range(n+1),2):
        for k,r in enumerate(radii):
            if dist[u][v] <= r:
                cnf.append([-var(u,k),-var(v,k)])
    with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
        if not s.solve():
            proof = checked_rup(cnf,s.get_proof())
            print("CHECKED PINNED UNSAT", "base",sorted(g.edges()),"edge",edge,
                  "root",n,"RUP text zlib/base85",proof,flush=True)
            raise SystemExit
        pos = {x for x in s.get_model() if x>0}
    classes = [[v for v in range(n+1) if var(v,k) in pos] for k in range(4)]
    assert sorted(v for cls in classes for v in cls) == list(range(n+1))
    assert n in classes[0]
    for cls,r in zip(classes,radii):
        for u,v in combinations(cls,2):
            assert nx.shortest_path_length(h,u,v) > r
    return "".join(next(c for c,cls in zip("AB23",classes) if v in cls)
                   for v in range(n+1))

with TemporaryDirectory() as td:
    exe = str(Path(td)/"cubic_enumerator")
    subprocess.run(["g++","-O2","-std=c++17","-x","c++","-","-o",exe],
                   input=source,text=True,check=True)
    for n,expected in [(4,1),(6,2),(8,5),(10,19),(12,85),(14,509)]:
        result = subprocess.run([exe,str(n)],text=True,capture_output=True,check=True)
        rows = result.stdout.splitlines()
        assert len(rows)==expected, (n,len(rows),expected)
        orbit_count = edge_count = 0
        sample = None
        for line in rows:
            masks = list(map(int,line.split()))
            assert len(masks)==n
            g = nx.Graph()
            g.add_nodes_from(range(n))
            g.add_edges_from((u,v) for u,v in combinations(range(n),2)
                             if masks[u] & (1<<v))
            assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
            assert masks == [sum(1<<w for w in g[v]) for v in range(n)]
            autos = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
            unseen = set(g.edges())
            while unseen:
                u,v = min(unseen)
                orbit = {tuple(sorted((p[u],p[v]))) for p in autos}
                assert (u,v) in orbit and orbit <= unseen
                unseen -= orbit
                witness = pinned(g,(u,v))
                orbit_count += 1
                edge_count += len(orbit)
                if sample is None and "2" in witness and "3" in witness:
                    sample = (sorted(g.edges()),(u,v),witness)
        assert edge_count == expected*3*n//2
        print("order",n,"discovery labellings",result.stderr.strip(),"bases",expected,
              "pinned SAT orbits",orbit_count,"covered edges",edge_count,flush=True)
        if n==14:
            print("order-14 certificate example: base edges, subdivided edge, "
                  "colours in label order with root last:",sample,flush=True)
```
