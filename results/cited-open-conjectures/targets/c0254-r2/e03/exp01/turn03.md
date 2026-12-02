```python
from pathlib import Path
import gzip, json, subprocess, time

work, = Path(".").glob("rootblocks-*/k0.jsonl.gz")
work = work.parent
source = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
struct Hist { long long count=0, weight=0; int shape, root, word; };
int main() {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int n,m; if (!(cin>>n>>m)) return 1;
    vector<pair<int,int>> E(m);
    for(auto &[u,v]:E) cin>>u>>v;
    uint64_t pat[6]={};
    for(int v=0;v<6;v++) for(int b=0;b<64;b++)
        if((b>>v)&1) pat[v]|=uint64_t(1)<<b;
    map<uint64_t,Hist> hist;
    int L[9], shape=0;
    while(cin>>L[0]) {
        for(int i=1;i<m;i++) cin>>L[i];
        int nr; cin>>nr;
        int roots[9], weights[9], rootmask=0;
        for(int i=0;i<nr;i++) {
            cin>>roots[i]>>weights[i];
            roots[i]-=n;
            rootmask|=1<<roots[i];
        }
        int N=n, adj[15][3]={}, deg[15]={}, nb[15]={};
        auto add=[&](int a,int b) {
            assert(a!=b && !(nb[a]&(1<<b)) && deg[a]<3 && deg[b]<3);
            adj[a][deg[a]++]=b; adj[b][deg[b]++]=a;
            nb[a]|=1<<b; nb[b]|=1<<a;
        };
        for(int i=0;i<m;i++) {
            auto [u,v]=E[i];
            for(int j=0;j<L[i];j++) { add(u,N); u=N++; }
            add(u,v);
        }
        for(int i=0;i<N;i++) assert(deg[i]==(i<n?3:2));
        int t=N-n, W=1<<t, lim=1<<N;
        alignas(64) uint32_t rows[9][2][512]={}, dp[512];
        for(int hi=0;hi<lim;hi+=64) {
            uint64_t col[15], alive=lim<64?(uint64_t(1)<<lim)-1:~uint64_t(0);
            for(int v=0;v<N;v++)
                col[v]=v<6?pat[v]:uint64_t(0)-uint64_t((hi>>v)&1);
            for(int v=0;v<N && alive;v++) {
                uint64_t a=~(col[v]^col[adj[v][0]]), b=~(col[v]^col[adj[v][1]]);
                uint64_t bad=a&b;
                if(v<n) bad|=(a|b)&~(col[v]^col[adj[v][2]]);
                alive&=~bad;
            }
            while(alive) {
                int mask=hi+__builtin_ctzll(alive);
                alive&=alive-1;
                int colors=mask>>n;
                if(!(colors&rootmask)) continue;
                int loaded=0;
                // Bit j means D=1+2*(j-16). Every evaluated root is black.
                dp[0]=1u<<(16+__builtin_popcount(unsigned(mask&((1<<n)-1)))-n/2);
                for(int r=0;r<t;r++) {
                    int s=1<<r;
                    bool black=colors&s;
                    bool load=nb[n+r]&(black?mask:~mask);
                    if(load) loaded|=s;
                    // Lower half keeps A (zero). Upper half chooses B:
                    // opposite gives +/-2; matching gives zero iff load is zero.
                    uint32_t keep=load?0u:~0u;
                    if(black)
                        for(int j=0;j<s;j++) dp[s+j]=(dp[j]<<1)|(dp[j]&keep);
                    else
                        for(int j=0;j<s;j++) dp[s+j]=(dp[j]>>1)|(dp[j]&keep);
                }
                for(int i=0;i<nr;i++) {
                    int r=roots[i];
                    if(!((colors>>r)&1)) continue;
                    auto *row=rows[r][(loaded>>r)&1];
                    for(int j=0;j<W;j++) row[j]|=dp[j];
                }
            }
        }
        for(int i=0;i<nr;i++) {
            int r=roots[i];
            // Root's bit is zero: no gadget contribution, root's +1 already in dp[0].
            for(int j=0;j<W;j++) if(!(j&(1<<r))) {
                uint64_t key=rows[r][0][j]|(uint64_t(rows[r][1][j])<<32);
                auto &h=hist[key];
                if(!h.count) { h.shape=shape; h.root=n+r; h.word=j; }
                ++h.count; h.weight+=weights[i];
            }
        }
        ++shape;
    }
    for(auto &[key,h]:hist)
        cout<<uint32_t(key)<<' '<<(key>>32)<<' '<<h.count<<' '<<h.weight<<' '
            <<h.shape<<' '<<h.root<<' '<<h.word<<'\n';
}
"""
exe = work / "portdp"
build = subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-x", "c++",
                        "-", "-o", str(exe)], input=source, text=True, capture_output=True)
assert build.returncode == 0, build.stderr

driver = '''
from pathlib import Path
from collections import Counter
import gzip, json, subprocess, time
def run_kernel(work, kid):
    with gzip.open(work / f"k{kid}.jsonl.gz", "rt") as inp:
        n, E = json.loads(next(inp))
        data = [f"{n} {len(E)}", " ".join(str(x) for edge in E for x in edge)]
        expected = weighted = 0
        for line in inp:
            L, roots = json.loads(line)
            data.append(" ".join(map(str, [*L, len(roots), *(x for pair in roots for x in pair)])))
            expected += len(roots) << (sum(L)-1)
            weighted += sum(w for _, w in roots) << (sum(L)-1)
    start = time.monotonic()
    res = subprocess.run([str((work / "portdp").resolve())], input="\\\\n".join(data)+"\\\\n",
                         text=True, capture_output=True, check=True)
    records = [tuple(map(int, line.split())) for line in res.stdout.splitlines()]
    assert sum(row[2] for row in records) == expected
    assert sum(row[3] for row in records) == weighted
    counts, raw = Counter(), Counter()
    for lo, hi, c, w, *_ in records:
        typ = ("M" if (lo|hi)&(1<<16) else "") + ("F" if lo&(1<<15) else "") or "neither"
        counts[typ] += c
        raw[typ] += w
    (work / f"hist{kid}.txt").write_text(res.stdout)
    print(f"k{kid} tables={len(records)} rooted-rep={dict(counts)} kernel-labeled={dict(raw)} "
          f"native-seconds={time.monotonic()-start:.2f}", flush=True)
'''
(work / "driver.py").write_text(driver)
exec(driver)
for kid in (0, 1, 2):
    run_kernel(work, kid)
```
