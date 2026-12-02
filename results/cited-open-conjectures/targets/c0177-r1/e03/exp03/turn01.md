```python
import collections
import functools
import itertools
import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import time

import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

start = time.monotonic()
work = pathlib.Path(tempfile.mkdtemp(prefix="fullerene-parity-"))
expected = {40: 40, 42: 45, 44: 89, 46: 116, 48: 199, 50: 271, 52: 437}
print("work:", work, flush=True)

def planar_code(data):
    pos = 0
    while pos < len(data):
        if data[pos:pos+2] == b">>":
            pos = data.index(b"<<", pos) + 2
        n = data[pos]
        pos += 1
        assert 0 < n < 128
        rot = []
        for _ in range(n):
            end = data.index(0, pos)
            rot.append([x-1 for x in data[pos:end]])
            pos = end + 1
        incident, faces = {}, []
        for u, row in enumerate(rot):
            for v in row:
                if (u, v) in incident:
                    continue
                a, b = u, v
                face = []
                while (a, b) not in incident:
                    incident[a, b] = len(faces)
                    face.append(a)
                    b_row = rot[b]
                    a, b = b, b_row[(b_row.index(a)+1) % len(b_row)]
                assert (a, b) == (u, v)
                faces.append(face)
        if all(len(row) == 3 for row in rot):
            yield [[incident[u, v] for v in row] for u, row in enumerate(rot)]
        else:
            assert all(len(f) == 3 for f in faces)
            yield faces

catalogue = []
bucky = shutil.which("buckygen")
if bucky:
    for n, count in expected.items():
        p = subprocess.run([bucky, str(n//2+2)], capture_output=True, timeout=30)
        if p.returncode or not p.stdout.startswith(b">>planar_code"):
            break
        batch = list(planar_code(p.stdout))
        if len(batch) != count or any(len(t) != n for t in batch):
            break
        catalogue.extend(batch)

if len(catalogue) == sum(expected.values()):
    print("generator: buckygen", flush=True)
else:
    # Wind a triangulated disk from an oriented triangle. At its first
    # boundary vertex either add a new triangle with a new vertex, or
    # close the fan if the resulting interior degree will be 5 or 6.
    # Deduplicate by the full rooted rotation code, allowing reflection.
    print("generator: offline face spirals; compare distinct counts with census", flush=True)
    source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using H=uint64_t;
U adj[30]={};
int degs[30]={};
deque<int> rim{0,1,2};
vector<array<int,3>> faces{{0,1,2}};
unordered_set<string> seen;
void add(int a,int b){adj[a]|=U(1)<<b;adj[b]|=U(1)<<a;++degs[a];++degs[b];}
void del(int a,int b){adj[a]^=U(1)<<b;adj[b]^=U(1)<<a;--degs[a];--degs[b];}
H mix(H a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
void record(int n){
    if(n<22)return;
    int succ[30][30],pred[30][30];
    for(auto f:faces)for(int j=0;j<3;j++){
        int a=f[j],b=f[(j+1)%3],c=f[(j+2)%3];
        succ[a][b]=c;pred[a][c]=b;
    }
    H h[30],z[30];
    for(int i=0;i<n;++i)h[i]=degs[i];
    for(int it=0;it<3;++it){
        for(int i=0;i<n;++i)z[i]=mix(h[i]);
        for(int i=0;i<n;++i){
            H s=z[i]*37;
            for(U m=adj[i];m;m&=m-1)s+=z[__builtin_ctz(m)];
            h[i]=s;
        }
    }
    H lo=*min_element(h,h+n);
    string best;
    for(int root=0;root<n;++root)if(h[root]==lo){
        H vl=~H(0);
        for(U m=adj[root];m;m&=m-1)vl=min(vl,h[__builtin_ctz(m)]);
        for(U m=adj[root];m;m&=m-1){
            int v=__builtin_ctz(m);
            if(h[v]!=vl)continue;
            for(int flip=0;flip<2;++flip){
                int ids[30],q[30],parent[30],k=1;
                fill(ids,ids+n,-1);q[0]=root;ids[root]=0;parent[root]=v;
                string s;s.reserve(7*n);
                for(int j=0;j<k;++j){
                    int a=q[j],b=parent[a];
                    s.push_back(char(degs[a]));
                    for(int t=0;t<degs[a];++t){
                        if(ids[b]<0){ids[b]=k;q[k++]=b;parent[b]=a;}
                        s.push_back(char(ids[b]));
                        b=flip?pred[a][b]:succ[a][b];
                    }
                }
                if(best.empty()||s<best)best=s;
            }
        }
    }
    if(seen.insert(best).second){
        for(auto f:faces)printf("%d %d %d ",f[0],f[1],f[2]);
        puts("");
    }
}
void grow(int n,int p,int h){
    int a=rim.front(),b=rim[1],c=rim.back();
    if(degs[a]>=5){
        if(rim.size()==3){
            if(degs[b]>=5 && degs[c]>=5){
                faces.push_back({a,c,b});record(n);faces.pop_back();
            }
        }else if(p+(degs[a]==5)<=12 && h+(degs[a]==6)<=16 &&
                 degs[b]<6 && degs[c]<6 && !(adj[b]&(U(1)<<c))){
            add(b,c);rim.pop_front();faces.push_back({a,c,b});
            grow(n,p+(degs[a]==5),h+(degs[a]==6));
            faces.pop_back();rim.push_front(a);del(b,c);
        }
    }
    if(n<28 && degs[a]<6 && degs[c]<6 && !(a==0 && degs[a]==5)){
        add(a,n);add(c,n);rim.push_back(n);faces.push_back({a,c,n});
        grow(n+1,p,h);
        faces.pop_back();rim.pop_back();del(c,n);del(a,n);
    }
}
int main(){add(0,1);add(1,2);add(2,0);grow(3,0,0);}
'''
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No C++ compiler either; pure-Python fallback needed.")
        raise SystemExit
    exe = str(work / "spirals")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=source, text=True, check=True)
    result = subprocess.run([exe], capture_output=True, text=True, check=True, timeout=150)
    catalogue = []
    for line in result.stdout.splitlines():
        it = iter(map(int, line.split()))
        catalogue.append(list(zip(it, it, it)))

counts = collections.Counter(map(len, catalogue))
print("distinct graphs:", sorted(counts.items()), "census match:", counts == expected, flush=True)

def unpack(tris):
    n = len(tris)
    nf = n//2 + 2
    around = [[] for _ in range(nf)]
    sides = collections.defaultdict(list)
    for v, tri in enumerate(tris):
        assert len(set(tri)) == 3
        for f in tri:
            around[f].append(v)
        for a,b in itertools.combinations(sorted(tri), 2):
            sides[a,b].append(v)
    g = nx.Graph()
    g.add_nodes_from(range(n))
    dual = nx.Graph()
    dual.add_nodes_from(range(nf))
    for (a,b), vs in sides.items():
        assert len(vs) == 2
        g.add_edge(*vs)
        dual.add_edge(a,b)
    assert nx.is_connected(g) and all(d == 3 for _, d in g.degree())
    assert sorted(map(len, around)) == [5]*12+[6]*(nf-12)
    return g, dual, around, sides

def pairing(tris):
    _, dual, around, _ = unpack(tris)
    pent = [i for i,f in enumerate(around) if len(f)==5]
    ds = [nx.single_source_shortest_path_length(dual,v) for v in pent]
    @functools.lru_cache(None)
    def opt(mask):
        if not mask:
            return 0
        low = mask & -mask
        i = low.bit_length()-1
        rest = mask ^ low
        m = rest
        best = 100
        while m:
            bit = m & -m
            j = bit.bit_length()-1
            best = min(best, ds[i][pent[j]]+opt(rest^bit))
            m ^= bit
        return best
    return opt((1<<12)-1)

ranked = sorted(((pairing(t), t) for t in catalogue), key=lambda x:-x[0])
(work/"ranked.json").write_text(json.dumps(ranked))
print("dual pairing sum histogram:", sorted(collections.Counter(s for s,_ in ranked).items()),
      "generation/ranking seconds:", round(time.monotonic()-start,1), flush=True)

def test(tris):
    g, dual, around, sides = unpack(tris)
    n = len(g)
    C = list(range(1, n+1))
    D = list(range(n+1, 2*n+1))
    dists = dict(nx.all_pairs_shortest_path_length(g))
    common = [[-C[v],-D[v]] for v in g]
    for v,w in itertools.combinations(range(n),2):
        for vars_,r in ((C,2),(D,3)):
            if dists[v][w] <= r:
                common.append([-vars_[v],-vars_[w]])
    for face in around:
        if len(face)==5:
            common.append([x for v in face for x in (C[v],D[v])])
    parity = []
    boundary = [[] for _ in around]
    for mark,((a,b),(v,w)) in enumerate(sides.items(),2*n+1):
        boundary[a].append(mark)
        boundary[b].append(mark)
        parity.append([-mark,C[v],D[v],C[w],D[w]])
    for bits in boundary:
        for mask in range(1<<len(bits)):
            if (mask.bit_count()-len(bits))%2:
                parity.append([-x if (mask>>i)&1 else x for i,x in enumerate(bits)])
    top = 2*n+len(sides)
    def minimum(full, lower):
        clauses = common+parity if full else common
        # The closed neighborhoods of D are disjoint and each has size 4.
        for k in range(lower, n//4+1):
            bound = CardEnc.atmost(lits=D, bound=k, top_id=top).clauses
            with Solver(name="g4", bootstrap_with=clauses+bound) as solver:
                if not solver.solve():
                    continue
                model = set(solver.get_model())
            c = {v for v in g if C[v] in model}
            d = {v for v in g if D[v] in model}
            assert len(d)==k and c.isdisjoint(d)
            for vs,r in ((c,2),(d,3)):
                assert all(dists[v][w]>r for v,w in itertools.combinations(vs,2))
            assert all((c|d).intersection(f) for f in around if len(f)==5)
            if full:
                for bits in boundary:
                    assert sum(x in model for x in bits)%2 == len(bits)%2
                rest = g.subgraph(set(g)-c-d)
                assert nx.is_bipartite(rest)
                low = nx.bipartite.color(rest)
                colours = "".join("2" if v in c else "3" if v in d else "AB"[low[v]]
                                  for v in range(n))
                assert all(colours[v]!=colours[w] or dists[v][w]>
                           {"A":1,"B":1,"2":2,"3":3}[colours[v]]
                           for v,w in itertools.combinations(range(n),2))
                return k,colours
            return k,(sorted(c),sorted(d))
        return None,None
    hit,hw = minimum(False,0)
    full,cw = minimum(True,hit or 0)
    g6 = nx.to_graph6_bytes(g,header=False).decode().strip()
    return hit,full,g6,hw,cw

hist = collections.Counter()
examples = set()
with (work/"results.jsonl").open("w",buffering=1) as out:
    for idx,(s,tris) in enumerate(ranked):
        if time.monotonic()-start > 260:
            print("time guard at index",idx,flush=True)
            break
        hit,full,g6,hw,cw = test(tris)
        hist[len(tris),s,hit,full] += 1
        print(json.dumps([idx,len(tris),s,hit,full,g6,hw,cw]),file=out)
        if full is None or (s,hit,full) not in examples:
            print("example (order, pairing, hit-min, parity-min, graph6, hit witness, colouring):",
                  (len(tris),s,hit,full,g6,hw,cw),flush=True)
            examples.add((s,hit,full))
        if full is None:
            print("unrestricted candidate index:",idx,flush=True)
            break
print("exact joint histogram (order, pairing, hitting minimum, parity minimum):",sorted(hist.items()),
      "tested:",sum(hist.values()),"seconds:",round(time.monotonic()-start,1),flush=True)
```
