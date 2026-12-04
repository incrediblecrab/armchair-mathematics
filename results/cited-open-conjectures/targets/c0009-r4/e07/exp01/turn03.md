```python
import base64, itertools, shutil, subprocess, tempfile, zlib
from collections import Counter
from pathlib import Path

raw = zlib.decompress(base64.b85decode(
    "c-mw5&+vi2p`PI%V@*L#f!&Vg`VWi@3=9VjJoqioz<?sjw-2kNodq795J@zh0P#~VcK"))
pairs = list(itertools.combinations(range(22), 2))
graphs = []
for k in range(4):
    v = int.from_bytes(raw[29*k:29*k+29], "little")
    g = [0]*22
    for b,(i,j) in enumerate(pairs):
        if v>>b & 1:
            g[i] |= 1<<j
            g[j] |= 1<<i
    assert sum(x.bit_count() for x in g)==182
    reps = [g.index(x) for x in dict.fromkeys(g)]
    q = [sum(((g[i]>>j)&1)<<u for u,j in enumerate(reps)) for i in reps]
    w = [g.count(g[i]) for i in reps]
    assert len(q)==8
    wagner = [sum(1<<((i+d)%8) for d in (1,4,7)) for i in range(8)]
    words = [tuple(w[t] for t in p) for p in itertools.permutations(range(8))
             if all(((q[p[i]]>>p[j])&1)==((wagner[i]>>j)&1)
                    for i,j in itertools.combinations(range(8),2))]
    print(k,"Wagner weights:",min(words) if words else None,
          "quotient rows:",q,"weights:",w,flush=True)
    graphs.append((q,w))
print("profile totals",sum([42794,37220,33114,15961,4399,3128,8308,1839,
                            4854,1804,1332,1990,639,38]),
      sum([150,3,10,21,9]),14+7,flush=True)

# Independent order check using masks of positions, not the previous
# row/column loss code. With 140 red edges all 140 peeling slots are used.
# Therefore at prefix length j+1 a right-starting path from its last vertex
# must have order at least min(j+1,9). No suffix or twin-exhaustion pruning.
src=r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
using namespace std;
using M=unsigned;
int blue[8],qty[8],word[22];
M red[23][8];
unsigned long long nodes[23];
bool stopped;
chrono::steady_clock::time_point deadline;
M below_max(M v){return v?(1u<<(31-__builtin_clz(v)))-1:0;}
bool dfs(int j,const M *row){
    ++nodes[j];
    if((nodes[j]&262143)==0 && chrono::steady_clock::now()>deadline){
        stopped=true;return false;
    }
    if(j==22)return true;
    for(int t=0;t<8;++t)if(qty[t]){
        M m=red[j][t];
        if(j && !m)continue;
        if(j>=2 && !(m&row[min(9,j+1)-1]))continue;
        // A right-starting path of order h>=3 at (i,j) exists precisely
        // for i in m & row[h-1]. A left-starting path needs a larger i'
        // supporting a right-starting path of order h-1 at (i',j).
        if((m&row[9]) || (m&below_max(m&row[8])))continue;
        M nr[10]={};
        nr[2]=row[2]|m;
        nr[3]=row[3]|(m&below_max(m));
        for(int h=4;h<=9;++h)nr[h]=row[h]|(m&below_max(m&row[h-2]));
        for(int u=0;u<8;++u)
            red[j+1][u]=red[j][u]|((M)(1^((blue[t]>>u)&1))<<j);
        --qty[t];word[j]=t;
        if(dfs(j+1,nr))return true;
        ++qty[t];
        if(stopped)return false;
    }
    return false;
}
int main(){
    for(int i=0;i<8;i++)if(scanf("%d",blue+i)!=1)return 2;
    for(int i=0;i<8;i++)if(scanf("%d",qty+i)!=1)return 2;
    deadline=chrono::steady_clock::now()+chrono::seconds(50);
    M empty[10]={};bool ok=dfs(0,empty);
    puts(ok?"FOUND":stopped?"PARTIAL":"EXHAUSTED");
    if(ok){printf("word ");for(int t:word)printf("%d",t);puts("");}
    printf("prefixes");for(auto n:nodes)printf(" %llu",n);puts("");
}
'''
with tempfile.TemporaryDirectory(prefix="r98bit_") as d:
    exe = str(Path(d)/"bit")
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3",
                    "-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    for k,(q,w) in enumerate(graphs):
        inp=" ".join(map(str,q+w))
        text=subprocess.run([exe],input=inp,text=True,capture_output=True,
                            timeout=58,check=True).stdout
        print(k,text,flush=True)
        for line in text.splitlines():
            if line.startswith("word "):
                ts=list(map(int,line[5:]))
                edges={(i,j) for i,j in pairs if q[ts[i]]>>ts[j]&1}
                def red(i,j): return (min(i,j),max(i,j)) not in edges
                alt=(0,9,1,8,2,7,3,6,4,5)
                I=R=C=0
                for a in itertools.combinations(range(22),10):
                    I+=all(red(a[i],a[j]) for i,j in itertools.pairwise(alt))
                    R+=all(red(a[9-i],a[9-j]) for i,j in itertools.pairwise(alt))
                for i,j,h in itertools.combinations(range(22),3):
                    C+=(i,j) in edges and (i,h) in edges and (j,h) in edges
                print("edges:",sorted(edges),"counts:",(I,R,C),flush=True)
```
