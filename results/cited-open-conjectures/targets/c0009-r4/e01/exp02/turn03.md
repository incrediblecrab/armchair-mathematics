```python
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# k=7, unit widths: classify mirror matchings by cyclic label isometries.
# Start with the antipodal matching, then allow increasingly long periods.
n, k, a = 20, 7, 9

def periodic_matchings(h):
    def extend(p):
        if -1 not in p:
            yield tuple(p)
            return
        x = p.index(-1)
        for y in range(n):
            if p[y] != -1 or not k <= (y-x) % n <= n-k:
                continue
            q = p.copy()
            for s in range(0, n, h):
                i, j = (x+s) % n, (y+s) % n
                if q[i] not in (-1, j) or q[j] not in (-1, i):
                    break
                q[i], q[j] = j, i
            else:
                yield from extend(q)
    yield from extend([-1]*n)

maps = [tuple((s+sign*x) % n for x in range(n))
        for s in range(n) for sign in (1, -1)]

def transform(p, f):
    q = [0]*n
    for x in range(n):
        q[f[x]] = f[p[x]]
    return tuple(q)

jobs = []
seen = set()
for h in (1, 2, 4, 5, 10):
    for p in periodic_matchings(h):
        if p in seen:
            continue
        seen.update(transform(p, f) for f in maps)
        aut = [f for f in maps if transform(p, f) == p]
        centers = [x for x in range(n) if x == min(f[x] for f in aut)]
        jobs.append((h, p, centers))
print("matching representatives grouped by least period:",
      {h: sum(j[0] == h for j in jobs) for h in (1, 2, 4, 5, 10)}, flush=True)

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdint>
using namespace std;
using Clock = chrono::steady_clock;
const int N=20;
int mate[N], z[N], centers[N], nc, bound;
unsigned char red[N][N], L[N][N], R[N][N];
uint64_t nodes=0;
bool expired=false;
Clock::time_point deadline;

bool extendible(int i,int j) {
    int l=L[i][j-1], r=R[i+1][j];
    if(red[z[i]][z[j]]) {
        L[i][j]=max(l,r+1);
        R[i][j]=max(r,l+1);
    } else {
        L[i][j]=l; R[i][j]=r;
    }
    return L[i][j]<bound && R[i][j]<bound;
}

bool search(int d, unsigned used) {
    if((++nodes & 16383)==0 && Clock::now()>deadline) expired=true;
    if(expired) return false;
    if(d==10) return true;
    int i=9-d,j=10+d;
    for(int t=0;t<(d==0?nc:N);++t) {
        int x=d==0?centers[t]:t, y=mate[x];
        if(used&(1u<<x)) continue;
        z[i]=x; z[j]=y;
        bool ok=true;
        for(int v=i+1; v<j && ok; ++v) ok=extendible(i,v);
        for(int v=j-1; v>i && ok; --v) ok=extendible(v,j);
        if(ok && extendible(i,j) && search(d+1,used|(1u<<x)|(1u<<y)))
            return true;
        if(expired) return false;
    }
    return false;
}

void certificate() {
    int c[2]={}, tri=0, rank[9]={0,8,1,7,2,6,3,5,4};
    for(unsigned s=0;s<(1u<<N);s++) if(__builtin_popcount(s)==9) {
        int v[9],t=0;
        for(int i=0;i<N;i++) if(s>>i&1) v[t++]=z[i];
        for(int h=0;h<2;h++) {
            bool ok=true;
            for(int i=1;i<9;i++) {
                int x=rank[i-1],y=rank[i];
                if(h) { x=8-x; y=8-y; }
                if(!red[v[x]][v[y]]) { ok=false; break; }
            }
            c[h]+=ok;
        }
    }
    for(int i=0;i<N;i++) for(int j=0;j<i;j++) for(int t=0;t<j;t++)
        tri+=!(red[z[i]][z[j]] || red[z[i]][z[t]] || red[z[j]][z[t]]);
    printf("host order:");
    for(int x:z) printf(" %d",x);
    printf("; direct P9 identity/reflection %d %d; blue triangles %d\n",c[0],c[1],tri);
    if(tri || (bound==9 && (c[0]||c[1]))) std::abort();
}

int main() {
    deadline=Clock::now()+chrono::seconds(238);
    for(int i=0;i<N;i++) {
        L[i][i]=R[i][i]=1;
        for(int j=0;j<N;j++) red[i][j]=min(abs(i-j),N-abs(i-j))<7;
    }
    int solved[11]={},h,job=0;
    while(scanf("%d",&h)==1) {
        for(int &x:mate) scanf("%d",&x);
        scanf("%d",&nc);
        for(int i=0;i<nc;i++) scanf("%d",&centers[i]);
        bound=9;
        if(search(0,0)) {
            printf("COUNTEREXAMPLE least period %d\n",h);
            certificate();
            break;
        }
        if(expired) break;
        ++solved[h];
        if(job++==0) {
            for(bound=10;bound<=21;bound++) {
                if(search(0,0)) {
                    printf("antipodal exact minimum of maximum red path orders: %d\n",bound-1);
                    certificate();
                    break;
                }
                if(expired) break;
            }
        }
        if(expired) break;
    }
    printf("fully excluded representatives by least period:");
    for(int t: {1,2,4,5,10}) printf(" %d:%d",t,solved[t]);
    printf("; visited %llu partial orders; time cutoff %d\n",
           (unsigned long long)nodes,(int)expired);
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("Native compiler unavailable; matching classification only.")
else:
    with TemporaryDirectory() as tmp:
        cpp, exe = Path(tmp)/"search.cpp", Path(tmp)/"search"
        cpp.write_text(src)
        subprocess.run([compiler, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
        data = "\n".join(" ".join(map(str, chain((h,), p, (len(c),), c)))
                         for h, p, c in jobs)
        print(subprocess.run([str(exe)], input=data, text=True, capture_output=True,
                             check=True, timeout=252).stdout)
```
