```python
from itertools import combinations, product
from collections import Counter
import os, shutil, subprocess, tempfile
from pathlib import Path

# Index i+5*j denotes r^i s^j. Vertices x_g=g and y_g=10+g.
G = range(10)
def mul(g, h):
    return ((g % 5 + (-1 if g >= 5 else 1) * (h % 5)) % 5
            + 5 * ((g // 5) ^ (h // 5)))

T, Ti = (1, 2, 5), (4, 3, 5)
counts, reps = Counter(), Counter()
jobs = bytearray()

for A in combinations(G, 4):
    images = [tuple(mul(h, a) for a in A) for h in G]
    if min(tuple(sorted(im)) for im in images) != A:
        continue
    stab = [tuple(A.index(i) for i in im) for im in images if tuple(sorted(im)) == A]
    choices = [[(a, mul(a, t), mul(mul(a, 5), ti)) for t in T for ti in Ti] for a in A]
    for digits in product(range(9), repeat=4):
        orbit = [tuple(digits[i] for i in perm) for perm in stab]
        if digits != min(orbit):
            continue
        w = 10 // orbit.count(digits)
        sw = [choices[i][d] for i, d in enumerate(digits)]
        edges = [(c, b) for a, b, c in sw]
        counts["raw"] += w
        reps["raw"] += 1
        if any(c == b for c, b in edges) or len(set(edges)) < 4:
            status = "duplicate_arc"
        else:
            parent = list(G)
            def root(i):
                while parent[i] != i:
                    i = parent[i]
                return i
            for c, b in edges:
                u, v = root(c), root(b)
                if u == v:  # Includes parallel edges after matching contraction.
                    status = "heavy_cycle"
                    break
                parent[u] = v
            else:
                status = "forest"
                jobs.append(w)
                for trip in sw:
                    jobs.extend(trip)
        counts[status] += w
        reps[status] += 1

assert counts["raw"] == 1377810
assert sum(jobs[::13]) == counts["forest"]
print("Labelled prescriptions:", dict(counts), "Left-translation orbits:", dict(reps), flush=True)

# The native kernel exhausts the 211 deletion sets without allocating a graph per set.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using U = uint32_t;
using Rows = array<U,20>;
const U ALL=(1u<<20)-1;
U bit(int i){return 1u<<i;}
struct Flood {
    U t[4][32]{};
    explicit Flood(const Rows &a){
        for(int j=0;j<4;j++) for(int m=1;m<32;m++)
            t[j][m]=t[j][m&(m-1)]|a[5*j+__builtin_ctz((unsigned)m)];
    }
    bool reaches(U seed,U want,U live) const {
        while((seed&want)!=want){
            U n=seed|(live&(t[0][seed&31]|t[1][(seed>>5)&31]|
                             t[2][(seed>>10)&31]|t[3][seed>>15]));
            if(n==seed) return false;
            seed=n;
        }
        return true;
    }
};
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    Rows base{};
    for(int g=0;g<10;g++){
        int j=g/5,i=g%5,sg=j?-1:1;
        U row=bit(5*j+(i+5+sg)%5)|bit(5*j+(i+5+2*sg)%5)|bit((g+5)%10);
        base[g]=row; base[g+10]=(row<<10)|bit(g);
    }
    array<U,211> dels{}; int nd=1;
    for(int i=0;i<20;i++) dels[nd++]=bit(i);
    for(int i=0;i<20;i++) for(int j=i+1;j<20;j++) dels[nd++]=bit(i)|bit(j);
    assert(nd==211);
    long long hist[15]{}, joint[11][5]{}, passReps=0, incidences=0;
    int id=0,best=-1,bestId=-1;
    array<int,14> bestW{};
    unsigned char rec[13];
    while(cin.read((char*)rec,13)){
        int w=rec[0]; Rows out=base,in{};
        array<int,14> u{},v{};
        for(int g=0;g<10;g++){u[g]=g+10;v[g]=g;}
        for(int j=0;j<4;j++){
            int a=rec[1+3*j], b=rec[2+3*j], c=rec[3+3*j], d=(a+5)%10;
            assert((out[a]&bit(b)) && (out[10+c]&bit(10+d)) && !(out[10+c]&bit(b)));
            out[a]=(out[a]^bit(b))|bit(10+d);
            out[10+c]=(out[10+c]^bit(10+d))|bit(b);
            u[10+j]=10+c;v[10+j]=b;
        }
        for(int i=0;i<20;i++) for(U z=out[i];z;z&=z-1)
            in[__builtin_ctz(z)]|=bit(i);
        Flood f(out),r(in);
        bool strong=true;
        for(U d:dels){
            U live=ALL^d, root=live&-live;
            if(!f.reaches(root,live,live)||!r.reaches(root,live,live)) strong=false;
        }
        if(strong){
            ++passReps;
            array<int,14> witness; witness.fill(-1);
            int orig=0,added=0;
            for(int e=0;e<14;e++){
                U tail=bit(u[e]),head=bit(v[e]),others=out[u[e]]^head;
                for(U d:dels){
                    if(d&(tail|head)) continue;
                    // A simple bypass takes another first arc and never revisits its tail.
                    U live=ALL^(d|tail);
                    if(!f.reaches(others&live,head,live)){
                        if(witness[e]<0) witness[e]=(int)d;
                        incidences+=w;
                    }
                }
                if(witness[e]>=0) (e<10?orig:added)++;
            }
            hist[orig+added]+=w; joint[orig][added]+=w;
            if(orig+added>best){best=orig+added;bestId=id;bestW=witness;}
        }
        ++id;
    }
    cout<<"processed "<<id<<" strong_orbits "<<passReps<<" labelled_bridge_incidences "<<incidences<<"\n";
    cout<<"hist";for(auto h:hist)cout<<" "<<h;cout<<"\n";
    for(int a=0;a<=10;a++)for(int b=0;b<=4;b++)if(joint[a][b])
        cout<<"matching_added "<<a<<" "<<b<<" "<<joint[a][b]<<"\n";
    cout<<"best "<<best<<" "<<bestId;
    for(int m:bestW)cout<<" "<<m;
    cout<<"\n";
}
'''
compiler = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if compiler is None:
    print("Native kernel not run: no local C++ compiler.", flush=True)
else:
    with tempfile.TemporaryDirectory() as tmp:
        cpp, exe = Path(tmp)/"dihedral.cpp", Path(tmp)/"dihedral"
        cpp.write_text(src)
        subprocess.run([compiler, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
        result = subprocess.run([str(exe)], input=jobs, stdout=subprocess.PIPE, check=True).stdout.decode()
    print(result, end="")
    lines = result.splitlines()
    assert int(lines[0].split()[1]) == len(jobs)//13
    hist = list(map(int, lines[1].split()[1:]))
    print("Labelled strong passers:", sum(hist), "forest connectivity failures:", counts["forest"]-sum(hist))
    best, idx, *masks = map(int, lines[-1].split()[1:])
    if idx >= 0:
        rec = jobs[13*idx:13*idx+13]
        sw = [tuple(rec[i:i+3]) for i in (1,4,7,10)]
        arcs = {(off+g,off+mul(g,t)) for off in (0,10) for g in G for t in T}
        arcs.update((10+g,g) for g in G)
        for a,b,c in sw:
            d = mul(a,5)
            arcs.difference_update(((a,b),(10+c,10+d)))
            arcs.update(((a,10+d),(10+c,b)))
        V = set(range(20))
        def rows(E):
            return [{v for u,v in E if u == i} for i in range(20)]
        def reach(adj, start, S):
            seen, stack = {start}, [start]
            while stack:
                fresh = adj[stack.pop()] - seen - S
                seen.update(fresh)
                stack.extend(fresh)
            return seen
        out, rev = rows(arcs), rows({(v,u) for u,v in arcs})
        assert len(arcs)==70 and all((len(out[i]),len(rev[i])) == ((3,4) if i<10 else (4,3)) for i in V)
        heavy = [(10+g,g) for g in G] + [(10+c,b) for a,b,c in sw]
        assert set(heavy) == {(u,v) for u,v in arcs if len(out[u])>3 and len(rev[v])>3}
        DS = [set(d) for n in range(3) for d in combinations(range(20),n)]
        for S in DS:
            live = V-S
            assert all(reach(adj,min(live),S)==live for adj in (out,rev))
        print("Attainer switches (a,b,c):",sw,"; connectivity passed",len(DS),"of",len(DS))
        found = 0
        for e, mask in zip(heavy,masks):
            u,v = e
            adj = rows(arcs-{e})
            hits = [(S,L) for S in DS if u not in S and v not in S
                    if v not in (L:=reach(adj,u,S))]
            assert (sum(1<<i for i in hits[0][0]) if hits else -1) == mask
            if hits:
                S,L = hits[0]
                assert {(i,j) for i,j in arcs if i in L and j not in L|S} == {e}
                print("Critical heavy arc",e,"S",sorted(S),"reachable L",sorted(L),"witness count",len(hits))
                found += 1
        assert found == best == max(i for i,n in enumerate(hist) if n)
        print("Independently verified attainer:",found,"critical heavy;",14-found,"removable.")
```
