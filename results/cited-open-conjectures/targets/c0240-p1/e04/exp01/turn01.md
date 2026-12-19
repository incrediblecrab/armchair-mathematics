```python
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import shutil
import subprocess
import tempfile

import networkx as nx

# Generate affine classes. Along a witnessing step, the six points form
# complete cycles and at most two noncyclic runs: edges = 6 - number of runs.
cpp = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Shape=array<int,6>;
using Key=uint64_t;
struct Map {int u,v;};
int n,g,m,gg[325],prod[325][325];
vector<int> normal[325],units,lens;
bool occ[325];
Shape d;
unordered_set<Key> classes;
unordered_set<string> signatures;
int invol, fresh;

Key canonical(const Shape &a){
    int delta[6][6],count[325]={};
    for(int i=0;i<6;i++) for(int j=i+1;j<6;j++){
        int x=a[j]-a[i]; if(x<0)x+=n;
        delta[i][j]=x; delta[j][i]=n-x; ++count[gg[x]];
    }
    int best=0,cost=1000000;
    for(int i=0;i<6;i++) for(int j=i+1;j<6;j++){
        int x=delta[i][j],h=gg[x],v=count[h]*int(normal[x].size());
        if(v<cost || (v==cost && h<best)){best=h;cost=v;}
    }
    Key ans=~Key(0);
    for(int i=0;i<6;i++) {
        delta[i][i]=0;
        for(int j=0;j<6;j++) if(i!=j && gg[delta[i][j]]==best)
            for(int u:normal[delta[i][j]]){
                Shape b;
                for(int k=0;k<6;k++) b[k]=prod[u][delta[i][k]];
                sort(b.begin(),b.end());
                Key z=0; for(int v:b)z=(z<<9)|v;
                ans=min(ans,z);
            }
    }
    return ans;
}
void emit(){
    if(!classes.insert(canonical(d)).second)return;
    if(n%2==0){
        int pairs=0;
        for(int i=0;i<6;i++)for(int j=0;j<i;j++)
            pairs+=(abs(d[i]-d[j])==n/2);
        invol+=(pairs>=2);
    }
    // Equality partition, not numerical ordering, of all labelled triple sums.
    unsigned char label[325]={},next=0;
    string s;
    for(int i=0;i<6;i++)for(int j=i;j<6;j++)for(int k=j;k<6;k++){
        int v=(d[i]+d[j]+d[k])%n;
        if(!label[v])label[v]=++next;
        s.push_back(char(label[v]));
    }
    if(signatures.insert(s).second){
        ++fresh;
        cout<<"R "<<n;
        for(int v:d)cout<<" "<<v;
        cout<<"\n";
    }
}
void extend(int depth,int used,const vector<Map>&stab){
    if(depth==int(lens.size())){assert(used==6);emit();return;}
    int l=lens[depth],domain=(l==m?g:n);
    bool seen[325]={};
    for(int x=0;x<domain;x++){
        if(seen[x])continue;
        bool ok=true;
        for(int j=0;j<l;j++)if(occ[(x+j*g)%n])ok=false;
        if(l<m && (occ[(x+n-g)%n] || occ[(x+l*g)%n]))ok=false;
        if(!ok)continue;
        vector<Map> child;
        bool last=(depth+1==int(lens.size()));
        for(auto f:stab){
            int y=(prod[f.u][x]+f.v)%domain;
            seen[y]=true;
            if(!last && y==x)child.push_back(f);
        }
        for(int j=0;j<l;j++){int z=(x+j*g)%n;occ[z]=true;d[used+j]=z;}
        extend(depth+1,used+l,child);
        for(int j=0;j<l;j++)occ[(x+j*g)%n]=false;
    }
}
void layout(int cycles,vector<int> runs){
    lens.assign(cycles,m);lens.insert(lens.end(),runs.begin(),runs.end());
    int l=lens[0];
    for(int j=0;j<l;j++){d[j]=j*g;occ[d[j]]=true;}
    vector<Map> stab;
    for(int u:units)if(prod[u][g]==g)
        for(int v=0;v<n;v+=(l==m?g:n))stab.push_back({u,v});
    extend(1,l,stab);
    for(int j=0;j<l;j++)occ[j*g]=false;
}
int main(){
    for(n=6;n<=324;n++){
        classes.clear();units.clear();invol=fresh=0;
        for(int x=0;x<n;x++){normal[x].clear();gg[x]=gcd(n,x);}
        for(int u=1;u<n;u++)if(gg[u]==1){
            units.push_back(u);
            for(int x=0;x<n;x++){
                prod[u][x]=u*x%n;
                if(prod[u][x]==gg[x])normal[x].push_back(u);
            }
        }
        for(g=1;g<n;g++)if(n%g==0){
            m=n/g;
            for(int c=0;c*m<=6;c++){
                int r=6-c*m;
                if(!r)layout(c,{});
                if(r>0 && r<m)layout(c,{r});
                for(int a=1;a<m && a<r;a++)
                    if(r-a<=a && r-a<m)layout(c,{a,r-a});
            }
        }
        if(n<=16){
            unordered_set<Key> brute;
            for(int a=1;a<n;a++)for(int b=a+1;b<n;b++)
            for(int c=b+1;c<n;c++)for(int e=c+1;e<n;e++)for(int f=e+1;f<n;f++){
                Shape q={0,a,b,c,e,f};
                int diff[325]={};
                for(int x:q)for(int y:q)if(x!=y)++diff[(x+n-y)%n];
                if(*max_element(diff+1,diff+n)>=4)brute.insert(canonical(q));
            }
            assert(brute==classes);
        }
        cout<<"N "<<n<<" "<<classes.size()<<" "<<invol<<" "<<fresh<<"\n"<<flush;
    }
}
"""

stats = Counter()
by_k = Counter()
hard = (0, None)
largest_pool = (0, None)

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def decide(pool, A):
    global hard
    # Delete vertices whose entire closed neighborhood weighs less than 65.
    while sum(pool.values()) >= 65:
        bad = [p for p in pool
               if sum(w for q, w in pool.items() if p & q) < 65]
        if not bad:
            break
        for p in bad:
            del pool[p]
    if sum(pool.values()) < 65:
        return None
    stats["after_degree_pruning"] += 1
    if A.bit_count() == 2:
        # Incompatibilities are bipartite except for isolated (universal
        # compatibility) vertices. Integer min-cut gives the exact optimum.
        a = A & -A
        left = [p for p in pool if p & A == a]
        right = [p for p in pool if p & A == A ^ a]
        net = nx.DiGraph()
        net.add_nodes_from((-1, -2))
        inf = sum(pool.values()) + 1
        for p in left:
            net.add_edge(-1, p, capacity=pool[p])
        for q in right:
            net.add_edge(q, -2, capacity=pool[q])
        for p in left:
            for q in right:
                if not p & q:
                    net.add_edge(p, q, capacity=inf)
        cut, (src, sink) = nx.minimum_cut(net, -1, -2)
        optimum = sum(pool.values()) - cut
        stats["two_placement_flows"] += 1
        stats["largest_flow_optimum"] = max(stats["largest_flow_optimum"], optimum)
        if optimum < 65:
            return None
        return {p for p in pool if p & A == A} | (set(left) & src) | (set(right) & sink)

    masks = sorted(pool, key=lambda p: (-p.bit_count(), -pool[p], p))
    w = [pool[p] for p in masks]
    adj = [sum(1 << j for j, q in enumerate(masks) if p != q and p & q)
           for p in masks]
    calls = 0

    def search(V, need):
        nonlocal calls
        calls += 1
        if need <= 0:
            return ()
        # Each independent color class contributes at most one copy of
        # its layer weight. An insufficient partial cover forces branching
        # on at least one of the still-uncovered vertices.
        active = V
        residual = w.copy()
        covered = 0
        while active:
            available = active
            color = []
            while available:
                b = available & -available
                i = b.bit_length() - 1
                color.append(i)
                available &= ~(b | adj[i])
            layer = min(residual[i] for i in color)
            if covered + layer >= need:
                break
            covered += layer
            for i in color:
                residual[i] -= layer
                if residual[i] == 0:
                    active ^= 1 << i
        while active:
            b = active & -active
            i = b.bit_length() - 1
            V ^= b
            active ^= b
            got = search(V & adj[i], need - w[i])
            if got is not None:
                return (masks[i],) + got
        return None

    sol = search((1 << len(masks)) - 1, 65)
    stats["color_searches"] += 1
    stats["color_nodes"] += calls
    if calls > hard[0]:
        hard = (calls, (current_n, current_D, list(indices(A)), len(pool)))
    return sol

def test(n, D):
    global largest_pool, current_n, current_D
    current_n, current_D = n, D
    allbits = (1 << n) - 1
    def shift(p, t):
        return ((p << t) & allbits) | (p >> (n - t))

    pts = [sum(1 << ((x - y) % n) for y in D) for x in D]
    holes = [0] * 64
    pm = [allbits] * 64
    for s in range(1, 64):
        b = s & -s
        i = b.bit_length() - 1
        holes[s] = holes[s ^ b] | (1 << D[i])
        pm[s] = pm[s ^ b] & pts[i]
    w0 = Counter(pm)
    direct = None
    if n <= 12:
        blocks = [shift(holes[63], t) for t in range(n)]
        allholes = {shift(h, t) for h in holes for t in range(n)}
        direct = Counter(sum(1 << t for t, block in enumerate(blocks) if not h & ~block)
                         for h in allholes)

    # An empty hole is universal; a nonempty family of size 65 has a
    # nonempty minimum-placement anchor. Equal anchor masks give the same test.
    for A in sorted(set(pm[1:])):
        k = A.bit_count()
        by_k[k] += 1
        if k == 1:
            continue
        stats["multiple_anchor_masks"] += 1
        M = sum(w for p, w in w0.items() if p.bit_count() >= k)
        common = sum(w for p, w in w0.items() if p & A == A)
        if min(k * M - (k - 1) * common, n * M // k) < 65:
            continue
        pool = {}
        for t in indices(A):
            for p, w in w0.items():
                if p.bit_count() >= k:
                    q = shift(p, t)
                    # All holes of exact mask q lie in each placement of q.
                    if q in pool:
                        assert pool[q] == w
                    pool[q] = w
        if direct is not None:
            assert pool == {p:w for p,w in direct.items() if p & A and p.bit_count() >= k}
        total = sum(pool.values())
        if total > largest_pool[0]:
            largest_pool = (total, (n, D, list(indices(A))))
        if total < 65:
            continue
        stats["pools_at_least_65"] += 1
        sol = decide(pool, A)
        if sol is not None:
            sol = set(sol)
            chosen = sorted({shift(h, t) for t in indices(A) for h, p in zip(holes, pm)
                             if shift(p, t) in sol})[:65]
            assert len(chosen) == len(set(chosen)) == 65
            blocks = [shift(holes[63], t) for t in range(n)]
            hist = Counter()
            for i, h in enumerate(chosen):
                for h2 in chosen[i:]:
                    count = sum(not ((h | h2) & ~block) for block in blocks)
                    assert count > 0
                    hist[count] += 1
            assert sum(hist.values()) == 2145
            print("VERIFIED_HIT", "n", n, "D", D, "holes",
                  [list(indices(h)) for h in chosen], "common_placement_hist", dict(hist),
                  flush=True)
            return True
    return False

# If there is no native compiler, still perform an independent exact first
# tranche rather than assuming anything about the rest of the sweep.
def portable_records():
    seen_signatures = set()
    for n in range(6, 25):
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        seen = set()
        c = iv = fresh = 0
        for tail in combinations(range(1, n), 5):
            D = (0,) + tail
            if D in seen:
                continue
            ds = Counter((x-y) % n for x in D for y in D if x != y)
            if max(ds.values()) < 4:
                continue
            c += 1
            iv += n % 2 == 0 and ds[n//2] >= 4
            seen.update(tuple(sorted((u*(x-a)) % n for x in D)) for a in D for u in units)
            labels = {}
            sig = bytes(labels.setdefault((D[i]+D[j]+D[k]) % n, len(labels))
                        for i in range(6) for j in range(i,6) for k in range(j,6))
            if sig not in seen_signatures:
                seen_signatures.add(sig)
                fresh += 1
                yield "R " + " ".join(map(str, (n,) + D))
        yield f"N {n} {c} {iv} {fresh}"

def consume(records):
    classes = invol = patterns = 0
    last = 0
    for line in records:
        tag, *v = line.split()
        n, *v = map(int, v)
        if tag == "R":
            patterns += 1
            if test(n, tuple(v)):
                return True
        else:
            assert tag == "N"
            last = n
            classes += v[0]
            invol += v[1]
            stats["pattern_count_check"] += v[2]
            if n in (16, 24, 50, 100, 150, 200, 250, 300, 324):
                print("through", n, "affine_classes", classes, "order_two_classes", invol,
                      "labelled_patterns", patterns, "target_pools", stats["pools_at_least_65"],
                      flush=True)
    assert patterns == stats["pattern_count_check"]
    print("NO_HIT", "through", last, "classes", classes, "order_two", invol,
          "patterns", patterns, "anchor_masks_by_k", dict(sorted(by_k.items())),
          "stats", dict(stats), "largest_pool", largest_pool, "hardest_color_search", hard,
          flush=True)
    return False

compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if compiler is None:
    consume(portable_records())
else:
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "six")
        subprocess.run([compiler, "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
                       input=cpp, text=True, check=True)
        with subprocess.Popen([exe], stdout=subprocess.PIPE, text=True) as proc:
            try:
                hit = consume(proc.stdout)
            finally:
                if proc.poll() is None and 'hit' in locals() and hit:
                    proc.terminate()
            if not hit:
                assert proc.wait() == 0
```
