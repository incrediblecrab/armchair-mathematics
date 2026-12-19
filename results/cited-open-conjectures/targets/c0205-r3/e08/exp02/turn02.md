```python
from itertools import combinations, product
from collections import defaultdict, Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

p = (0, 2, 1, 4, 3, 6, 5)
pm = [sum(1 << p[j] for j in range(7) if m >> j & 1) for m in range(128)]
halves = defaultdict(list)
choices = [[sum(1 << j for j in c)
            for c in combinations([j for j in range(7) if j != i], d)]
           for i,d in ((1,2),(3,3),(5,3))]
for r,(a,b,c) in product((6,24,96), product(*choices)):
    rows = (r,a,pm[a],b,pm[b],c,pm[c])
    margin = tuple(4-sum(row >> j & 1 for row in rows) for j in range(7))
    if min(margin) >= 0:
        halves[margin].append(rows)

edges = [(i,j) for i in range(7) for j in range(7) if (i,j)<(p[i],p[j])]
def heavy(ids):
    return [e for k in ids for i,j in [edges[k]] for e in ((i,j),(p[i],p[j]))]
def forest(es):
    roots = list(range(14))
    def root(x):
        while x != roots[x]:
            x = roots[x]
        return x
    for i,j in es:
        u,v = root(7+i),root(j)
        if u == v:
            return False
        roots[u] = v
    return True
def perms():
    for s,t,u,v in product(range(2), repeat=4):
        x,y = (5,3) if v else (3,5)
        yield (0,1+s,2-s,x+t,x+1-t,y+u,y+1-u)
lookup = {e:k for k in range(24) for e in heavy([k])}
maps = {tuple(lookup[(pa[j],pb[i]) if tr else (pb[i],pa[j])] for i,j in edges)
        for pa,pb in product(perms(),perms()) if pa[1]==pb[1] for tr in (0,1)}
jobs, seen = [], set()
for ids in combinations(range(24),5):
    if ids in seen:
        continue
    orbit = {tuple(sorted(g[k] for k in ids)) for g in maps}
    seen.update(orbit)
    es = heavy(ids)
    da = tuple(sum(j==v for i,j in es) for v in range(7))
    db = tuple(sum(i==v for i,j in es) for v in range(7))
    if da in halves and db in halves and forest(es):
        jobs.append((ids,len(orbit),da,db))
assert len(jobs)==423 and len(seen)==42504
margins = sorted({d for ids,w,da,db in jobs for d in (da,db)})
data = [str(len(margins))]
for d in margins:
    data.append(str(len(halves[d])))
    data.extend(" ".join(map(str,h)) for h in halves[d])
data.append(str(len(jobs)))
for ids,w,da,db in jobs:
    data.append(" ".join(map(str,[w,margins.index(da),margins.index(db)]+
                             [v for e in heavy(ids) for v in e])))

# A cut of a completed graph factors into a cut in A and a cut in B.
# With the fixed interclass arcs inspected, compatible halfgraph pairs form
# a Cartesian rectangle. Union these rectangles as bitsets, independently
# for failure of connectivity and for deletion of each single heavy arc.
src = r'''
#include <array>
#include <vector>
#include <map>
#include <cassert>
#include <algorithm>
#include <iostream>
using namespace std;
using U = unsigned long long;
using Bits = array<U,15>;
struct Cut { int u,w,id; };
struct Group {
    int n,nw;
    vector<Bits> masks;
    vector<vector<int>> members;
    array<vector<Cut>,3> cuts;
    void read() {
        cin>>n; nw=(n+63)/64; assert(nw<=15);
        vector<array<unsigned char,128>> dest(n);
        for(int i=0;i<n;++i){
            int r[7]; for(int &x:r) cin>>x;
            dest[i][0]=0;
            for(int u=1;u<128;++u)
                dest[i][u]=dest[i][u&(u-1)]|r[__builtin_ctz(u)];
        }
        map<Bits,int> index;
        for(int u=0;u<128;++u) for(int w=0;w<128;++w){
            if(u&w) continue;
            int s=7-__builtin_popcount(unsigned(u|w));
            if(s>2) continue;
            Bits m{};
            bool any=false;
            for(int i=0;i<n;++i) if(!(dest[i][u]&w)){
                m[i/64]|=1ULL<<(i%64); any=true;
            }
            if(!any) continue;
            auto ins=index.emplace(m,(int)masks.size());
            int id=ins.first->second;
            if(ins.second){
                masks.push_back(m); members.emplace_back();
                for(int i=0;i<n;++i)
                    if((m[i/64]>>(i%64))&1) members.back().push_back(i);
            }
            cuts[s].push_back({u,w,id});
        }
    }
};
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int ng; cin>>ng; vector<Group> gs(ng); for(auto &g:gs) g.read();
    int nj; cin>>nj;
    array<U,7> total{},weighted{},sample{};
    int best=-1;
    for(int job=0;job<nj;++job){
        int weight,ia,ib; cin>>weight>>ia>>ib;
        auto &A=gs[ia]; auto &B=gs[ib];
        int tails[128]{},heads[128]{};
        for(int e=0;e<10;++e){
            int i,j; cin>>i>>j;
            for(int v=0;v<128;++v){
                if(v&(1<<i)) tails[v]|=1<<e;
                if(v&(1<<j)) heads[v]|=1<<e;
            }
        }
        int nw=B.nw;
        vector<Bits> accum(A.masks.size()*6,Bits{});
        vector<char> used(accum.size(),0);
        for(int sa=0;sa<=2;++sa) for(int sb=0;sb<=2-sa;++sb)
            for(auto a:A.cuts[sa]) for(auto b:B.cuts[sb]){
                // B is stored transposed: b.u is W_B and b.w is U_B.
                if(!(a.u|b.w) || !(a.w|b.u) || (a.u&b.u&7)) continue;
                int cross=tails[b.w]&heads[a.w];
                if((cross&(cross-1)) || (cross&0x2aa)) continue;
                // Slot 0: empty crossing. Slot 1..5: the first edge
                // of that orbit is the unique crossing, not the whole orbit.
                int slot=a.id*6+(cross ? 1+__builtin_ctz(cross)/2 : 0);
                used[slot]=1;
                for(int t=0;t<nw;++t) accum[slot][t]|=B.masks[b.id][t];
            }
        vector<array<Bits,6>> flags(A.n,array<Bits,6>{});
        for(int slot=0;slot<(int)used.size();++slot) if(used[slot])
            for(int i:A.members[slot/6]){
                auto &z=flags[i][slot%6];
                for(int t=0;t<nw;++t) z[t]|=accum[slot][t];
            }
        auto score=[&](int i,int j){
            auto &z=flags[i]; U bit=1ULL<<(j%64); int t=j/64;
            if(z[0][t]&bit) return -1;
            int h=0; for(int k=1;k<=5;++k) h+=bool(z[k][t]&bit);
            return h;
        };
        ++sample[1+score(job*71%A.n,job*97%B.n)];
        array<U,7> cnt{};
        for(int i=0;i<A.n;++i) for(int t=0;t<nw;++t){
            auto &z=flags[i];
            U valid=~0ULL;
            if(t+1==nw && B.n%64) valid=(1ULL<<(B.n%64))-1;
            U good=valid&~z[0][t];
            cnt[0]+=__builtin_popcountll(valid&~good);
            U x=z[1][t], y=z[2][t], v=z[3][t], a=x^y^v, b=(x&y)|((x^y)&v);
            x=z[4][t]; y=z[5][t];
            U lo=a^x^y, d=(a&x)|((a^x)&y), mid=b^d, hi=b&d;
            for(int k=0;k<=5;++k){
                U m=good&(k&1?lo:~lo)&(k&2?mid:~mid)&(k&4?hi:~hi);
                cnt[k+1]+=__builtin_popcountll(m);
                if(m && k>best){
                    int j=t*64+__builtin_ctzll(m);
                    assert(score(i,j)==k);
                    best=k; cout<<"BEST "<<k<<" "<<job<<" "<<i<<" "<<j<<endl;
                }
            }
        }
        U sum=0;
        for(int k=0;k<7;++k){
            sum+=cnt[k]; total[k]+=cnt[k]; weighted[k]+=weight*cnt[k];
        }
        assert(sum==U(A.n)*B.n);
        if((job+1)%100==0) cout<<"DONE "<<job+1<<endl;
    }
    for(auto &h:{total,weighted,sample}){
        cout<<"HIST"; for(U v:h) cout<<" "<<v; cout<<endl;
    }
}
'''
with TemporaryDirectory() as td:
    cpp,exe = Path(td)/"cuts.cpp",Path(td)/"cuts"
    cpp.write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    text = subprocess.run([str(exe)],input="\n".join(data)+"\n",text=True,
                          capture_output=True,check=True,timeout=240).stdout
print(text, end="")
hw,hl,hs = [list(map(int,l.split()[1:])) for l in text.splitlines() if l.startswith("HIST")]
assert sum(hw)==159479566 and sum(hl)==8986011384 and hs==[272,151,0,0,0,0,0]
print("histogram columns: not strongly 3-connected, followed by strong with 0,1,2,3,4,5 critical heavy orbits")
print("histogram rows: one heavy representative each; all labeled forests; turn-1 cross-check")

k,job,i,j = list(map(int,[l for l in text.splitlines() if l.startswith("BEST")][-1].split()[1:]))
ids,w,da,db = jobs[job]
ha,hb = halves[da][i],halves[db][j]
out = list(ha)+[sum((hb[t]>>v&1)<<(7+t) for t in range(7)) for v in range(7)]
for t in range(3):
    out[t] |= 1<<(7+t)
es = [(7+u,v) for u,v in heavy(ids)]
for u,v in es:
    out[u] |= 1<<v
F = (1<<14)-1
deleted = [sum(1<<v for v in s) for t in range(3) for s in combinations(range(14),t)]
def reach(rows,root,live):
    seen = todo = 1<<root
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen
rev = [sum((r>>v&1)<<u for u,r in enumerate(out)) for v in range(14)]
assert [(out[v].bit_count(),rev[v].bit_count()) for v in range(14)]==[(3,4)]*7+[(4,3)]*7
for s in deleted:
    live = F^s
    root = (live & -live).bit_length()-1
    assert reach(out,root,live)==reach(rev,root,live)==live
print("best rows:",out,"strong deletion checks:",len(deleted))
cert,rem = [],[]
for u,r in enumerate(out):
    for v in range(14):
        if not (r>>v&1):
            continue
        out[u] ^= 1<<v
        for s in deleted:
            if s & ((1<<u)|(1<<v)):
                continue
            U = reach(out,u,F^s)
            if not (U>>v&1):
                cert.append((u,v,s,U))
                break
        else:
            rem.append((u,v))
        out[u] ^= 1<<v
assert len(cert)==39+2*k and set(rem)<=set(es)
print("critical arcs:",len(cert),"/ 49; heavy (tail,head,S-mask,U-mask):",
      [c for c in cert if c[:2] in es])
if rem:
    import networkx as nx
    u,v = rem[0]
    G = nx.DiGraph()
    G.add_nodes_from(range(14))
    G.add_edges_from((a,b) for a,r in enumerate(out) for b in range(14)
                     if r>>b&1 and (a,b)!=(u,v))
    paths = list(nx.node_disjoint_paths(G,u,v))[:3]
    assert len(paths)==3 and sum(len(q)-2 for q in paths)==len({x for q in paths for x in q[1:-1]})
    print("removable:",rem,"; bypasses for", (u,v), paths)
else:
    print("all single-arc deletion certificates:",cert)
```
