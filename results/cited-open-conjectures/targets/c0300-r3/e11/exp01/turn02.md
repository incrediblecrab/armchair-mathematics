```python
from pathlib import Path
import itertools as it, pickle, subprocess, shutil, time
from collections import Counter, defaultdict

work = Path("/home/runner/work/_temp/w/tetra38-hmy885qh")
with (work / "catalog.pkl").open("rb") as f:
    catalog = pickle.load(f)

masks = [i for i in range(256) if i.bit_count() == 3]
def coord(t):
    x,y,z = t
    return ((x&y).bit_count(), (x&z).bit_count(), (y&z).bit_count(), (x&y&z).bit_count())
rep = {}
for y,z in it.product(masks, repeat=2):
    t = (masks[0],y,z)
    rep.setdefault(coord(t),t)
points = sorted(rep)
idx = {x:i for i,x in enumerate(points)}
perms = list(it.permutations(range(3)))
trans = [[idx[coord(tuple(rep[x][i] for i in perm))] for x in points] for perm in perms]
print("discrete trace laws", len(points), flush=True)

src = r'''
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
using U = uint64_t;
struct Triple { int x[3]; };
U ok[56], full=(U(1)<<56)-1;
int n, adj[12];
bool solve(U *d, int todo, int pending){
    while(pending){
        int i=__builtin_ctz(pending);
        pending &= pending-1;
        if(!d[i]) return false;
        U allowed=ok[__builtin_ctzll(d[i])];
        for(int s=adj[i];s;s&=s-1){
            int j=__builtin_ctz(s);
            U z=d[j]&allowed;
            if(!z) return false;
            if(z!=d[j]){
                d[j]=z;
                if(!(z&(z-1))) pending |= 1<<j;
            }
        }
        todo &= ~(1<<i);
    }
    if(!todo) return true;
    int best=-1, k=57;
    for(int s=todo;s;s&=s-1){
        int i=__builtin_ctz(s), l=__builtin_popcountll(d[i]);
        if(l<k){k=l;best=i;}
    }
    for(U h=d[best];h;h&=h-1){
        U e[12]; std::copy(d,d+n,e);
        e[best]=h&-h;
        if(solve(e,todo,1<<best)) return true;
    }
    return false;
}
int main(){
    int m[56];for(int i=0;i<56;i++)scanf("%d",m+i);
    for(int i=0;i<56;i++)for(int j=0;j<56;j++)if(!(m[i]&m[j]))ok[i]|=U(1)<<j;
    int N;scanf("%d",&N);std::vector<Triple> r(N);
    for(auto &t:r)for(int &x:t.x)scanf("%d",&x);
    int nt;
    while(scanf("%d%d",&n,&nt)==2){
        for(int i=0;i<n;i++)scanf("%d",adj+i);
        for(int l=0;l<nt;l++){
            Triple t;for(int &x:t.x)scanf("%d",&x);
            for(const auto &q:r){
                U d[12]; std::fill(d,d+n,full);
                int pending=0;bool valid=true;
                for(int j=0;j<3;j++){
                    int i=t.x[j];pending |= 1<<i;
                    d[i]&=U(1)<<q.x[j]; if(!d[i]) valid=false;
                }
                putchar(valid && solve(d,(1<<n)-1,pending)?'1':'0');
            }
            putchar('\n');
        }
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler for the small exact domain search"
source, exe = work/"trace_search.cpp", work/"trace_search"
source.write_text(src)
subprocess.run([compiler, "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
rows = [" ".join(map(str,masks)),str(len(points))]
rows += [" ".join(str(masks.index(y)) for y in rep[x]) for x in points]
for a,ts in catalog:
    rows += [f"{len(a)} {len(ts)}"," ".join(map(str,a))]
    rows.extend(" ".join(map(str,t)) for t in ts)
start=time.monotonic()
out = subprocess.run([str(exe)],input=("\n".join(rows)+"\n").encode(),
                     stdout=subprocess.PIPE,check=True,timeout=240).stdout.splitlines()
assert len(out)==sum(len(ts) for _,ts in catalog)
raw = [int(s[::-1],2) for s in out]
def mapbits(b,row):
    return sum(1<<j for i,j in enumerate(row) if b>>i&1)
def pattern(t):
    return (t[0]==t[1],t[0]==t[2],t[1]==t[2])
classes = defaultdict(dict)
cache = {}
k=0
for h,(a,ts) in enumerate(catalog):
    for t in ts:
        b=raw[k];k+=1
        if b not in cache:
            cache[b] = [mapbits(b,row) for row in trans]
        for perm,c in zip(perms,cache[b]):
            u=tuple(t[i] for i in perm)
            classes[pattern(u)].setdefault(c,(h,u))
mins={}
for pat,C in sorted(classes.items()):
    m=[]
    for b in sorted(C,key=lambda x:(x.bit_count(),x)):
        if not any((d&b)==d for d in m):
            m.append(b)
    mins[pat]=m
    print("repeat flags 01,02,12",pat,"distinct sets",len(C),"minimal",len(m),
          "minimal support sizes",dict(sorted(Counter(b.bit_count() for b in m).items())))
    for b in m[:12]:
        h,t=C[b]
        print("  representative",len(catalog[h][0]),catalog[h][0],t,"law bitset",b)
with (work/"discrete.pkl").open("xb") as f:
    pickle.dump((points,rep,trans,raw,dict(classes),mins),f)
print("exact integer search seconds",round(time.monotonic()-start,1),flush=True)
```
