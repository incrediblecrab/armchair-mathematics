```python
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path
import re
import shutil
import subprocess
import time

work = Path("ps30-uhx2e_fj").resolve()
assert (work / "core.hpp").is_file() and (work / "balanced").is_file()
start = time.monotonic()

def run_balanced():
    proc = subprocess.run([str(work / "balanced"), "16015", "105"],
                          text=True, stdout=subprocess.PIPE, check=True, timeout=135)
    print(proc.stdout, end="", flush=True)
    (work / "balanced-continuation.txt").write_text(proc.stdout, encoding="ascii")
    m = re.search(r"collision-free indices=\[16015,(\d+)\) count=(\d+) "
                  r"prefix before start=(\d+) xor=(\d+) next=\d+/(\d+)", proc.stdout)
    if m:
        end, count, prefix, xor, batches = map(int, m.groups())
        assert prefix == 3161917733
        print("Balanced cumulative:", prefix + count, "trees;", end, "/", batches,
              "batches; xor", xor ^ 2142318487290234195, flush=True)
        if end == batches:
            assert prefix + count == 3855429766
    else:
        assert "TIED BATCH" in proc.stdout

run_balanced()

# Reuse bundle lists across profiles; changing a split does not change the forest.
r = [0]
for n in range(1, 16):
    counts = [1] + [0]*(n-1)
    for d in range(1, n):
        counts = [sum(counts[i-j*d]*comb(r[d]+j-1, j) for j in range(i//d+1))
                  for i in range(n)]
    r.append(counts[-1])
assert r[15] == 87811

@cache
def ways(xs):
    return prod(comb(r[d]+j-1, j) for d,j in Counter(xs).items())

@cache
def bundle_cost(xs):
    d = sum(xs)
    return ways(xs)*(8*(min(d, 29-d)+1) + 12)

rows = [tuple(map(int, line.split()))
        for line in (work / "splits.txt").read_text().splitlines()]
xslist = [row[2:] for row in rows]
cuts = [row[1] for row in rows]
assert len(xslist) == len(set(xslist)) == 4057
assert all(row[0] == len(row)-2 and sum(row[2:]) == 29 for row in rows)
uses = Counter()
options = []
for xs,i in zip(xslist,cuts):
    uses.update((xs[:i], xs[i:]))
    options.append([(j, xs[:j], xs[j:]) for j in range(1, len(xs))
                    if max(ways(xs[:j]), ways(xs[j:])) <= 210000])
order = sorted(range(len(rows)), key=lambda a: (-ways(xslist[a]), xslist[a]))
before = sum(bundle_cost(s) for s in uses)
for sweep in range(8):
    changed = 0
    for a in (order if sweep % 2 == 0 else reversed(order)):
        xs, old = xslist[a], cuts[a]
        uses[xs[:old]] -= 1
        uses[xs[old:]] -= 1
        def score(opt):
            j,u,v = opt
            return ((0 if uses[u] else bundle_cost(u)) + (0 if uses[v] else bundle_cost(v)),
                    ways(u)*ways(v), min(sum(u),sum(v)), j)
        j,u,v = min(options[a], key=score)
        cuts[a] = j
        uses.update((u,v))
        changed += j != old
    if not changed:
        break
live = [s for s,c in uses.items() if c]
assert sum(map(ways,xslist)) == 10975442036
with (work / "plan30.txt").open("w", encoding="ascii") as out:
    for xs,i in zip(xslist,cuts):
        print(len(xs), i, *xs, file=out)
print("Revised unique-centroid plan:", len(live), "bundle lists;",
      sum(ways(s) for s in live), "records; estimated packed bytes",
      before, "->", sum(bundle_cost(s) for s in live), flush=True)

src = r'''
#include "core.hpp"
#include <fstream>
#include <unordered_map>
using Table=unordered_map<Key,U>;
void save_counts(const string& filename,const Table& tab,U expected){
    map<Key,U> sorted(tab.begin(),tab.end());
    ofstream out(filename);
    assert(out);
    U total=0,big=0,single=0;
    Key peak=0;
    for(const auto& [key,v]:sorted){
        assert(v);
        out<<key<<" "<<v<<"\n";
        total+=v;
        single+=v==1;
        if(v>big){big=v;peak=key;}
    }
    out.close();
    assert(out && total==expected);
    cout<<filename<<" full batches="<<tab.size()<<" population="<<total
        <<" singleton batches="<<single<<" largest="<<big<<" key=(";
    for(int j=25;j>=0;j-=5)cout<<((peak>>j)&31)<<(j?",":")\n");
}
void census(){
    array<Table,16> roots;
    for(const auto& t:R)++roots[t.n][t.key];
    Table bal;
    vector<pair<Key,U>> halves(roots[15].begin(),roots[15].end());
    for(size_t i=0;i<halves.size();++i)for(size_t j=0;j<=i;++j){
        U x=halves[i].second,y=halves[j].second;
        bal[halves[i].first+halves[j].first]+=i==j?x*(x+1)/2:x*y;
    }
    save_counts("balanced-counts.txt",bal,3855429766ULL);

    // Logarithmic derivative of the multiset generating function, with a
    // separate marking variable for each of the six statistics.
    array<Table,30> forest;
    forest[0][0]=1;
    for(int n=1;n<=29;++n){
        auto& dst=forest[n];
        for(int d=1;d<=min(14,n);++d)
            for(int k=1;k*d<=n;++k)
                for(const auto& [rk,m]:roots[d]){
                    Key extra=k*rk;
                    U wt=d*m;
                    for(const auto& [key,v]:forest[n-k*d])
                        dst[key+extra]+=wt*v;
                }
        for(auto& kv:dst){assert(kv.second%n==0);kv.second/=n;}
    }
    save_counts("unique-counts.txt",forest[29],10975442036ULL);
}
void enumkeys(const vector<int>& ds,int i,int prev,Key k,Table& counts){
    if(i==int(ds.size())){++counts[k];return;}
    int d=ds[i],lo=(i && ds[i-1]==d)?prev:endn[d-1];
    for(int id=lo;id<endn[d];++id)enumkeys(ds,i+1,id,k+R[id].key,counts);
}
void plan_stats(){
    ifstream in("plan30.txt");
    assert(in);
    map<vector<int>,int> lookup;
    vector<vector<int>> lists;
    vector<pair<int,int>> jobs;
    auto get=[&](vector<int> s){
        auto it=lookup.find(s);
        if(it!=lookup.end())return it->second;
        int idx=int(lists.size()); lookup[s]=idx;lists.push_back(move(s));return idx;
    };
    int n,m;
    while(in>>n>>m){
        vector<int> xs(n);
        for(int& v:xs)in>>v;
        assert(in && 0<m && m<n);
        int a=get(vector<int>(xs.begin(),xs.begin()+m));
        int b=get(vector<int>(xs.begin()+m,xs.end()));
        jobs.emplace_back(a,b);
    }
    vector<U> groups;
    vector<map<Key,U>> coarse;
    U records=0,coeffbytes=0,ngroups=0;
    for(const auto& ds:lists){
        Table tab;
        enumkeys(ds,0,-1,0,tab);
        U population=0;int d=0;
        for(int v:ds)d+=v;
        coarse.emplace_back();
        for(const auto& kv:tab){
            ++coarse.back()[kv.first>>20];
            population+=kv.second;
        }
        records+=population;
        coeffbytes+=8*population*(min(d,29-d)+1);
        groups.push_back(tab.size());
        ngroups+=tab.size();
    }
    U alljobs=0;
    map<Key,U> coarsejobs;
    for(const auto& [l,r]:jobs){
        alljobs+=groups[l]*groups[r];
        for(const auto& [a,x]:coarse[l])for(const auto& [b,y]:coarse[r])
            coarsejobs[a+b]+=x*y;
    }
    U peak=0,sum=0;
    for(const auto& kv:coarsejobs){peak=max(peak,kv.second);sum+=kv.second;}
    assert(sum==alljobs && jobs.size()==4057);
    cout<<"Bundle census: records="<<records<<" packed coefficient bytes="<<coeffbytes
        <<" (profile,key) groups="<<ngroups<<" group-pair jobs before boundary filter="
        <<alljobs<<" max jobs per (leaves,pendant pairs)="<<peak<<endl;
}
int main(){initroots();census();plan_stats();}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc, "-O3", "-std=c++17", "-I", str(work), "-x", "c++", "-", "-o",
                str(work/"census")], input=src, text=True, check=True, timeout=45)
subprocess.run([str(work/"census")], cwd=work, check=True,
               timeout=max(15, int(280-(time.monotonic()-start))))
bc = [tuple(map(int,line.split())) for line in (work/"balanced-counts.txt").read_text().splitlines()]
assert len(bc) == 22737 and sum(v for _,v in bc[:16015]) == 3161917733
```
