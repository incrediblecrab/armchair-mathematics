```python
import os, subprocess, tempfile, time, json
from pathlib import Path
from math import factorial, comb
from fractions import Fraction as F
from collections import Counter

started = time.monotonic()
work = Path("/tmp/ht26-ghh7re1b")
if not work.is_dir():
    work = Path(tempfile.mkdtemp(prefix="ht26-census-"))
print("work:", work, flush=True)

# Tutte's rooted simple triangulation count. Inclusion-exclusion marks
# degree-three vertices: deleting k marked vertices leaves k distinct
# triangular faces in a smaller triangulation. The ratio corrects rerooting.
def rooted(n):
    m = n-3
    return 2*factorial(4*m+1)//(factorial(m+1)*factorial(3*m+2))

def target(n):
    return sum((-1)**k * F(n-2,n-k-2) * rooted(n-k) * comb(2*(n-k)-4,k)
               for k in range(n-2) if k <= 2*(n-k)-4)

cpp = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <cassert>
using namespace std;
constexpr int N=15, NF=2*N-4;
using T=array<array<int,3>,NF>;

struct Map {
    int next[N][N]{},prev[N][N]{},face[N][N]{},deg[N]{};
    explicit Map(const T &t) {
        for(int i=0;i<NF;i++)
            for(int j=0;j<3;j++){
                int a=t[i][j],b=t[i][(j+1)%3],c=t[i][(j+2)%3];
                next[a][b]=c+1; prev[a][c]=b+1; face[a][b]=i;
                ++deg[a];
            }
    }
    pair<string,int> canonical() const {
        // Use an invariant of the root flag to avoid traversing most roots.
        int peak=0;
        for(int a=0;a<N;a++) for(int b=0;b<N;b++) if(next[a][b]){
            int d=max(deg[next[a][b]-1],deg[prev[a][b]-1]);
            peak=max(peak,(deg[a]*N+deg[b])*N+d);
        }
        string best; int aut=0;
        for(int a=0;a<N;a++) for(int b=0;b<N;b++) if(next[a][b])
            for(int sign=0;sign<2;sign++){
                const auto &step=sign?next:prev;
                if((deg[a]*N+deg[b])*N+deg[step[a][b]-1]!=peak) continue;
                int id[N]{},ord[N],back[N],num=1;
                id[a]=1; ord[0]=a; back[a]=b;
                string s; s.reserve(7*N);
                for(int h=0;h<num;h++){
                    int u=ord[h],z=back[u];
                    s.push_back(char(deg[u]));
                    for(int i=0;i<deg[u];i++){
                        if(!id[z]) {ord[num]=z;id[z]=++num;back[z]=u;}
                        s.push_back(char(id[z]));
                        z=step[u][z]-1;
                    }
                    assert(z==back[u]);
                }
                assert(num==N);
                if(aut==0 || s<best){best=s;aut=1;}
                else if(s==best) ++aut;
            }
        assert(aut>0);
        return {best,aut};
    }
    string dual6(const T &t) const {
        bool adj[NF][NF]{};
        for(int i=0;i<NF;i++) for(int j=0;j<3;j++)
            adj[i][face[t[i][(j+1)%3]][t[i][j]]]=true;
        string s(1,char(63+NF)); int val=0,used=0;
        for(int j=1;j<NF;j++) for(int i=0;i<j;i++){
            val=2*val+adj[i][j];
            if(++used==6){s.push_back(char(63+val));used=val=0;}
        }
        if(used) s.push_back(char(63+(val<<(6-used))));
        return s;
    }
};
int main(){
    T seed;
    for(int i=2;i<N;i++){
        int j=(i+1==N)?2:i+1;
        seed[2*(i-2)]={0,i,j};seed[2*(i-2)+1]={1,j,i};
    }
    unordered_set<string> seen;
    vector<T> queue;
    auto add=[&](const T &t){
        Map m(t);
        auto [key,aut]=m.canonical();
        if(seen.insert(key).second){
            queue.push_back(t);
            cout<<aut<<" "<<m.dual6(t)<<"\n";
        }
    };
    add(seed);
    for(size_t h=0;h<queue.size();h++){
        T t=queue[h]; Map m(t);
        for(int u=0;u<N;u++) for(int v=u+1;v<N;v++){
            if(!m.next[u][v] || min(m.deg[u],m.deg[v])<=4) continue;
            int x=m.next[u][v]-1,y=m.next[v][u]-1;
            if(m.next[x][y]) continue;
            T s=t;
            s[m.face[u][v]]={v,x,y};s[m.face[v][u]]={u,y,x};
            add(s);
        }
    }
}
'''
(work/"flips.cpp").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3",str(work/"flips.cpp"),"-o",str(work/"flips")],
               check=True,timeout=40)
out = subprocess.check_output([str(work/"flips")],timeout=140)
records = [(int(a),g) for a,g in (line.split() for line in out.splitlines())]
flags = 12*(15-2)
assert all(flags%a==0 for a,g in records)
actual = sum(flags//a for a,g in records)
goal = target(15)
print("order 26:",len(records),"isomorphism classes; rooted mass",
      actual,"of",str(goal),"missing",str(goal-actual),
      "aut histogram",dict(sorted(Counter(a for a,g in records).items())),flush=True)
assert actual<=goal and goal.denominator==1
(work/"order26-census.txt").write_bytes(out)

if (work/"solver.py").is_file():
    exec(compile((work/"solver.py").read_text(),"solver.py","exec"))
    path = work/"order26-certificates.jsonl"
    counts, alphas = Counter(), Counter()
    best = None
    with path.open("w") as f:
        for i,(aut,g) in enumerate(records):
            G = nx.from_graph6_bytes(g)
            r = certify(G)
            assert r["aut"]==aut and r["graph6"].encode()==g
            f.write(json.dumps(r,separators=(",",":"))+"\n")
            counts[r["lower"],r["upper"]] += 1
            alphas[r["alpha"]] += 1
            if best is None or F(r["upper"])>F(best["upper"]):
                best=r
            if r["D"]>0:
                print("OBSTRUCTION:",json.dumps(r),flush=True)
                break
            if time.monotonic()-started>255:
                break
    print("verified prefix:",sum(counts.values()),"of",len(records),
          "alpha histogram",dict(alphas),"unequal optima",
          sum(v for (a,b),v in counts.items() if a!=b),flush=True)
    print("largest upper bound in prefix:",json.dumps(best),flush=True)
else:
    print("previous solver did not persist; census saved for next batch",flush=True)
print("elapsed:",round(time.monotonic()-started,2),flush=True)
```
