```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import subprocess, tempfile, time

# Self-contained: no files from earlier runs are needed.
kernels = [
    "01 01 01",
    "01 01 02 13 23 23",
    "01 02 03 12 13 23",
    "01 01 02 13 23 24 35 45 45",
    "01 01 02 13 24 24 35 35 45",
    "01 01 02 13 24 25 34 35 45",
    "01 02 03 12 14 25 34 35 45",
    "01 02 03 14 15 24 25 34 35",
]
expected_words = [19854, 377234, 290171, 3314558, 892604, 8295697, 6187506, 1103995]
expected_raw = [184320, 4933632, 6398970, 43929600, 32845824, 57171970, 72769545, 72769545]

def shapes(n, E):
    groups = defaultdict(list)
    for i, e in enumerate(E):
        groups[e].append(i)
    acts = []
    for p in permutations(range(n)):
        image = [tuple(sorted((p[u], p[v]))) for u, v in E]
        if Counter(image) != Counter(E):
            continue
        rev = tuple(p[u] > p[v] for u, v in E)
        for perm in product(*(permutations(groups[image[g[0]]]) for g in groups.values())):
            dst = [None] * len(E)
            for g, targets in zip(groups.values(), perm):
                for i, j in zip(g, targets):
                    dst[i] = j
            acts.append((tuple(dst), rev, tuple(sorted(range(len(E)), key=dst.__getitem__))))
    parallel = [(i, j) for g in groups.values() for i, j in combinations(g, 2)]
    for t in range(1, 10):
        seen = set()
        for slots in combinations_with_replacement(range(len(E)), t):
            L = [0] * len(E)
            for i in slots:
                L[i] += 1
            L = tuple(L)
            if L in seen or any(L[i] == L[j] == 0 for i, j in parallel):
                continue
            orbit, stab = set(), []
            for dst, rev, inv in acts:
                im = tuple(L[i] for i in inv)
                orbit.add(im)
                if im == L:
                    stab.append((dst, rev))
            seen.update(orbit)
            assert len(orbit)*len(stab) == len(acts)
            base = [n + sum(L[:i]) for i in range(len(E))]
            covered, roots = set(), []
            for i, length in enumerate(L):
                for j in range(length):
                    v = base[i] + j
                    if v in covered:
                        continue
                    eq = {base[dst[i]] + (length-1-j if rev[i] else j) for dst, rev in stab}
                    covered.update(eq)
                    roots.append((v, len(orbit)*len(eq)))
            assert len(covered) == t
            yield L, roots

native = r"""
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
struct H { long long c=0,w=0; int size=10000,shape=-1,root=-1,word=-1; };
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int n,m; cin>>n>>m;
    vector<pair<int,int>> E(m);
    for(auto &[u,v]:E) cin>>u>>v;
    uint64_t pat[6]={};
    for(int v=0;v<6;v++) for(int b=0;b<64;b++)
        if((b>>v)&1) pat[v]|=uint64_t(1)<<b;
    map<uint64_t,H> hist;
    int L[9], shape=0;
    while(cin>>L[0]){
        for(int i=1;i<m;i++) cin>>L[i];
        int nr; cin>>nr;
        int roots[9], weights[9], rootmask=0;
        for(int i=0;i<nr;i++){
            cin>>roots[i]>>weights[i]; roots[i]-=n;
            rootmask|=1<<roots[i];
        }
        int N=n, adj[15][3]={}, deg[15]={}, nb[15]={};
        auto add=[&](int a,int b){
            assert(a!=b && !(nb[a]&(1<<b)) && deg[a]<3 && deg[b]<3);
            adj[a][deg[a]++]=b; adj[b][deg[b]++]=a;
            nb[a]|=1<<b; nb[b]|=1<<a;
        };
        for(int i=0;i<m;i++){
            auto [u,v]=E[i];
            for(int j=0;j<L[i];j++){add(u,N); u=N++;}
            add(u,v);
        }
        for(int v=0;v<N;v++) assert(deg[v]==(v<n?3:2));
        int t=N-n, W=1<<t, lim=1<<N;
        alignas(64) uint32_t rows[9][2][512]={}, dp[512];
        for(int hi=0;hi<lim;hi+=64){
            uint64_t col[15], alive=lim<64?(uint64_t(1)<<lim)-1:~uint64_t(0);
            for(int v=0;v<N;v++)
                col[v]=v<6?pat[v]:uint64_t(0)-uint64_t((hi>>v)&1);
            for(int v=0;v<N && alive;v++){
                uint64_t a=~(col[v]^col[adj[v][0]]), b=~(col[v]^col[adj[v][1]]);
                uint64_t bad=a&b;
                if(v<n) bad|=(a|b)&~(col[v]^col[adj[v][2]]);
                alive&=~bad;
            }
            while(alive){
                int mask=hi+__builtin_ctzll(alive); alive&=alive-1;
                int colors=mask>>n;
                if(!(colors&rootmask)) continue;
                // Bit j denotes D=1+2*(j-16). Start with black root + kernel colors.
                dp[0]=1u<<(16+__builtin_popcount(unsigned(mask&((1<<n)-1)))-n/2);
                int loaded=0;
                for(int r=0;r<t;r++){
                    int s=1<<r; bool black=colors&s;
                    bool load=nb[n+r]&(black?mask:~mask);
                    if(load) loaded|=s;
                    // Zero decoration bit adds zero for A (or for the pre-counted root).
                    // B adds twice the vertex sign, or zero when its port can match.
                    uint32_t keep=load?0u:~0u;
                    if(black)
                        for(int j=0;j<s;j++) dp[s+j]=(dp[j]<<1)|(dp[j]&keep);
                    else
                        for(int j=0;j<s;j++) dp[s+j]=(dp[j]>>1)|(dp[j]&keep);
                }
                for(int i=0;i<nr;i++){
                    int r=roots[i];
                    if(!((colors>>r)&1)) continue;
                    auto *row=rows[r][(loaded>>r)&1];
                    for(int j=0;j<W;j++) row[j]|=dp[j];
                }
            }
        }
        for(int i=0;i<nr;i++){
            int r=roots[i];
            for(int j=0;j<W;j++) if(!(j&(1<<r))){
                uint64_t key=rows[r][0][j]|(uint64_t(rows[r][1][j])<<32);
                auto &h=hist[key]; ++h.c; h.w+=weights[i];
                int size=N+7*(t-1)+8*__builtin_popcount(unsigned(j));
                if(size<h.size){h.size=size; h.shape=shape; h.root=n+r; h.word=j;}
            }
        }
        ++shape;
    }
    for(auto &[key,h]:hist)
        cout<<uint32_t(key)<<' '<<(key>>32)<<' '<<h.c<<' '<<h.w<<' '
            <<h.shape<<' '<<h.root<<' '<<h.word<<' '<<h.size<<'\n';
}
"""

def vals(bits):
    return tuple(1+2*(j-16) for j in range(32) if bits >> j & 1)

def direct(n, E, L, root, word):
    adj = [[] for _ in range(n + sum(L))]
    def edge(u, v):
        adj[u].append(v)
        adj[v].append(u)
    N = n
    for (u, v), k in zip(E, L):
        for _ in range(k):
            edge(u, N)
            u, N = N, N+1
        edge(u, v)
    ans = [set(), set()]
    for mask in range(1 << N):
        if not (mask >> root & 1):
            continue
        sign = [1 if mask >> i & 1 else -1 for i in range(N)]
        load = [sum(sign[v] == sign[u] for u in adj[v]) for v in range(N)]
        if max(load) > 1:
            continue
        options = []
        for v in range(n, N):
            if v == root:
                continue
            if word >> (v-n) & 1:
                options.append((sign[v],) if load[v] else (sign[v], -sign[v]))
            else:
                options.append((-sign[v],))
        for contributions in product(*options):
            ans[load[root]].add(sum(sign) + sum(contributions))
    return tuple(tuple(sorted(row)) for row in ans)

all_counts, all_raw, reps = Counter(), Counter(), {}
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "dp")
    subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-x", "c++", "-", "-o", exe],
                   input=native, text=True, check=True)
    for kid, spec in enumerate(kernels):
        start = time.monotonic()
        E = [tuple(map(int, e)) for e in spec.split()]
        n = max(max(e) for e in E)+1
        blocks = list(shapes(n, E))
        lines = [f"{n} {len(E)}", " ".join(str(x) for e in E for x in e)]
        for L, roots in blocks:
            lines.append(" ".join(map(str, [*L, len(roots), *(x for pair in roots for x in pair)])))
        res = subprocess.run([exe], input="\n".join(lines)+"\n", text=True, capture_output=True, check=True)
        counts, raw = Counter(), Counter()
        records = [tuple(map(int, line.split())) for line in res.stdout.splitlines()]
        for lo, hi, c, w, shape, root, word, size in records:
            table = (vals(lo), vals(hi))
            key = ("M" if 1 in table[0]+table[1] else "")+("F" if -1 in table[0] else "") or "neither"
            counts[key] += c
            raw[key] += w
            L = blocks[shape][0]
            rep = (size, kid, L, root, word)
            if table not in reps or rep < reps[table][1]:
                reps[table] = (key, rep)
        for lo, hi, c, w, idx, r, word, size in sorted(records, key=lambda a:a[-1])[:2]:
            assert direct(n, E, blocks[idx][0], r, word) == (vals(lo), vals(hi))
        assert sum(counts.values()) == expected_words[kid] and sum(raw.values()) == expected_raw[kid]
        all_counts.update(counts)
        all_raw.update(raw)
        print(f"k{kid} tables={len(records)} rooted-rep={dict(counts)} kernel-labeled={dict(raw)} "
              f"seconds={time.monotonic()-start:.1f}", flush=True)

print("TOTAL rooted-rep:", dict(all_counts), "kernel-labeled:", dict(all_raw))
print("Distinct kernel tables by class:", dict(Counter(key for key, rep in reps.values())))
for kind in ("F", "neither"):
    matches = sorted((rep, tab) for tab, (key, rep) in reps.items() if key == kind)
    print(kind, "tables:", len(matches), "smallest representatives (expanded size,kid,L,root,B-mask), rows:", matches[:8])
```
