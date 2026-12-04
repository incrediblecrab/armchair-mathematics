```python
from itertools import combinations, permutations
from collections import Counter
import os, shutil, subprocess, tempfile

V = tuple(range(10))
E = tuple((u, v) for u, v in combinations(V, 2) if u < 4 or v == u + 1)
assert len(E) == 35
aut = [c + p for c in permutations(range(4))
       for p in (tuple(range(4, 10)), tuple(range(9, 3, -1)))]
perms = list(permutations(range(5)))
pid = {p: i for i, p in enumerate(perms)}
mul = [[pid[tuple(a[i] for i in b)] for b in perms] for a in perms]

seen, groups, templates = set(), {}, []
counts = Counter()
for W in combinations(V, 5):
    inside = {e for e in E if all(v in W for v in e)}
    if len(inside) < 9:
        continue
    order = W + tuple(v for v in V if v not in W)
    loc = {v: i for i, v in enumerate(order)}
    for d in E:
        overlap = len(inside) - (d in inside)
        if overlap < 9 or (W, d) in seen:
            continue
        stabilizer = set()
        for a in aut:
            w1 = tuple(sorted(a[v] for v in W))
            d1 = tuple(sorted(a[v] for v in d))
            seen.add((w1, d1))
            if (w1, d1) == (W, d):
                stabilizer.add(pid[tuple(loc[a[v]] for v in W)])
        key = tuple(sorted(stabilizer))
        gid = groups.setdefault(key, len(groups))
        adj = [0] * 10
        for u, v in E:
            if (u, v) != d:
                i, j = loc[u], loc[v]
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        templates.append((gid, loc[d[0]], loc[d[1]], *adj))
        counts[overlap] += 1

data = [f"{len(templates)} {len(groups)}"]
data.extend(" ".join(map(str, t)) for t in templates)
for A in groups:
    for B in groups:
        used, reps = set(), []
        for p in range(120):
            if p not in used:
                reps.append(p)
                used.update(mul[a][mul[p][b]] for a in A for b in B)
        assert len(used) == 120
        data.append(" ".join(map(str, [len(reps), *reps])))
print("Marked-template orbits by prescribed edges in W:", sorted(counts.items()),
      "induced groups:", len(groups), flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Graph = array<int,15>;
constexpr int ALL = (1<<15)-1;
int pc(int x) { return __builtin_popcount((unsigned)x); }
int idx(int x) { return __builtin_ctz((unsigned)x); }

template<int steps>
bool path(const Graph& g, int v, int unused) {
    int t = g[v] & unused;
    if constexpr (steps == 1) return t != 0;
    else while(t) {
        int b=t&-t; t-=b;
        if(path<steps-1>(g,idx(b),unused^b)) return true;
    }
    return false;
}
template<int left>
bool target(const Graph& g, int choices, int common) {
    if constexpr (left == 0) {
        for(int t=common;t;t&=t-1)
            if(path<5>(g,idx(t),common^(t&-t))) return true;
    } else {
        while(pc(choices)>=left) {
            int v=idx(choices); choices&=choices-1;
            int c=common&g[v];
            if(pc(c)>=5+left && target<left-1>(g,choices&g[v],c)) return true;
        }
    }
    return false;
}
struct Stats {
    long long total=0, free=0, hist[48]={};
    int best=48, d1=-1, d2=-1, extra=-1;
    Graph adj{};
} stats[3];

bool score(Graph& g,int cat,int d1,int d2,int extra) {
    auto& s=stats[cat]; ++s.total;
    int high=0,eight=0;
    for(int v=0;v<15;++v) {
        int d=pc(g[v]);
        if(d>=9) high|=1<<v;
        if(d==8) eight|=1<<v;
    }
    if(target<4>(g,high,ALL)) return false;
    ++s.free;
    int bad=0;
    for(int u=0;u<15;++u) {
        int missing=(ALL&~g[u])&~((1<<(u+1))-1);
        for(;missing;missing&=missing-1) {
            int v=idx(missing), ends=(1<<u)|(1<<v), common=g[u]&g[v];
            // A new copy uses uv. Every center other than u,v sees both.
            int cand=(high|(eight&ends))&(common|ends);
            bool ok=false;
            if(pc(common)>=4 && pc(cand)>=4) {
                g[u]|=1<<v; g[v]|=1<<u;
                ok=target<4>(g,cand,ALL);
                g[u]^=1<<v; g[v]^=1<<u;
            }
            bad+=!ok;
        }
    }
    assert(bad<=47);
    ++s.hist[bad];
    if(bad<s.best) {
        s.best=bad; s.adj=g; s.d1=d1; s.d2=d2; s.extra=extra;
    }
    return true;
}
struct Side { Graph g{}; int u,v,tag,wm; };
struct T { int group,u,v; array<int,10> g; };
Side make(const T& t,const array<int,5>& p,int offset) {
    Side s;
    auto f=[&](int i){return i<5?p[i]:i+offset;};
    s.u=f(t.u); s.v=f(t.v);
    s.tag=15*min(s.u,s.v)+max(s.u,s.v);
    for(int i=0;i<10;++i) for(int x=t.g[i];x;x&=x-1)
        s.g[f(i)]|=1<<f(idx(x));
    s.wm=0;
    for(int i=0,k=0;i<5;++i) for(int j=i+1;j<5;++j,++k)
        if(s.g[i]&(1<<j)) s.wm|=1<<k;
    return s;
}
int main() {
    int N,G; cin>>N>>G;
    vector<T> ts(N);
    for(auto& t:ts) {
        cin>>t.group>>t.u>>t.v;
        for(int& x:t.g) cin>>x;
    }
    vector<vector<int>> maps(G*G);
    for(auto& m:maps) {
        int n; cin>>n; m.resize(n);
        for(int& x:m) cin>>x;
    }
    vector<Side> L(N);
    vector<array<Side,120>> R(N);
    for(int i=0;i<N;++i) {
        array<int,5> p{0,1,2,3,4};
        L[i]=make(ts[i],p,0);
        int k=0;
        do { R[i][k++]=make(ts[i],p,5); } while(next_permutation(p.begin(),p.end()));
    }
    for(int i=0;i<N;++i) for(int j=i;j<N;++j) {
        const auto& a=L[i];
        for(int p:maps[ts[i].group*G+ts[j].group]) {
            const auto& b=R[j][p];
            int h=pc(a.wm&b.wm);
            if(h<9 || a.tag==b.tag || (a.g[b.u]&(1<<b.v)) ||
               (b.g[a.u]&(1<<a.v))) continue;
            Graph g;
            for(int v=0;v<15;++v) g[v]=a.g[v]|b.g[v];
            bool free=score(g,h-9,a.tag,b.tag,-1);
            if(h!=10) continue;
            if(!free) { stats[2].total+=45; continue; }
            int added=0;
            for(int u=0;u<15;++u) for(int v=u+1;v<15;++v) {
                int e=15*u+v;
                if((g[u]&(1<<v)) || e==a.tag || e==b.tag) continue;
                g[u]|=1<<v; g[v]|=1<<u;
                score(g,2,a.tag,b.tag,e);
                g[u]^=1<<v; g[v]^=1<<u; ++added;
            }
            assert(added==45);
        }
    }
    for(int k=0;k<3;++k) {
        auto& s=stats[k];
        cout<<"class "<<k<<" configurations "<<s.total<<" target-free "<<s.free
            <<" minimum "<<s.best<<" histogram";
        for(int b=0;b<=47;++b) if(s.hist[b]) cout<<" "<<b<<":"<<s.hist[b];
        cout<<"\n";
        if(s.free) {
            cout<<"best "<<k<<" "<<s.best<<" "<<s.d1<<" "<<s.d2<<" "<<s.extra;
            for(int x:s.adj) cout<<" "<<x;
            cout<<"\n";
        }
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; only the marked-template enumeration ran.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td, "glue")
        subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        result = subprocess.run([exe], input="\n".join(data)+"\n", text=True,
                                stdout=subprocess.PIPE, check=True).stdout
    print("Classes: 0=nine shared, 1=ten shared/base, 2=ten shared/one extra")
    print(result, end="")

    # Independent check on each minimizing graph, without center-degree or repair filters.
    def witness(g):
        for C in combinations(range(15), 4):
            if any(not (g[u] >> v & 1) for u, v in combinations(C, 2)):
                continue
            U = g[C[0]] & g[C[1]] & g[C[2]] & g[C[3]]
            if U.bit_count() < 6:
                continue
            def walk(P, options):
                if len(P) == 6:
                    return P
                choices = options if not P else options & g[P[-1]]
                while choices:
                    b = choices & -choices
                    choices -= b
                    ans = walk(P + (b.bit_length()-1,), options ^ b)
                    if ans is not None:
                        return ans
            P = walk((), U)
            if P is not None:
                return C, P

    for line in result.splitlines():
        if not line.startswith("best "):
            continue
        cat, score, d1, d2, extra, *g = map(int, line.split()[1:])
        assert len(g) == 15 and witness(g) is None
        assert sum(x.bit_count() for x in g) == 2*(58 if cat == 1 else 59)
        bad, repairs = [], {}
        for u, v in combinations(range(15), 2):
            if g[u] >> v & 1:
                continue
            g[u] ^= 1 << v
            g[v] ^= 1 << u
            w = witness(g)
            g[u] ^= 1 << v
            g[v] ^= 1 << u
            if w is None:
                bad.append((u, v))
            else:
                repairs[u, v] = w
        assert len(bad) == score
        assert divmod(d1, 15) in repairs and divmod(d2, 15) in repairs
        print("Verified class", cat, "marks", divmod(d1, 15), divmod(d2, 15),
              "extra", None if extra < 0 else divmod(extra, 15),
              "unrepaired", bad)
        if not bad:
            print("COUNTEREXAMPLE adjacency:", [[v for v in range(15) if x >> v & 1] for x in g])
            print("All added-edge (centers, ordered path) witnesses:", repairs)
```
