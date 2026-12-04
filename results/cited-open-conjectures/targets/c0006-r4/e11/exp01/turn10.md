```python
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from shutil import which
from itertools import combinations
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = uint64_t;
const int W[][8] = {
 {1,1,1,6,6,6,6,6},{1,1,2,5,6,6,6,6},{1,1,3,4,6,6,6,6},
 {1,2,2,5,5,6,6,6},{1,2,3,4,5,6,6,6}};
const int R[][8] = {
 {164,84,11,196,162,81,42,25},{138,69,50,49,140,76,162,81},
 {138,69,50,49,140,76,162,81},{134,81,41,84,42,148,138,97},
 {134,73,49,50,76,140,146,97}};
int g, remn[8], tag[33], row[33], cc[33], rc[33], B[8], floorv[34][33], room;
int caps[34];
U nodes, cells, bicpr, futpr, roots[8], depths[34], solutions;
vector<pair<int,int>> bic;

void visit(int j,int slack);

void scan(int j,int i,int b,int slack,int t,const int* tail) {
    ++cells;
    if(b>cc[j] || cc[j]-b>tail[i]+slack) return;
    if(i==j) {
        slack-=cc[j]-b;
        for(int d=min(rc[j],slack);d>=0;--d) {
            row[j]=rc[j]-d;
            if(row[j]>=floorv[j+1][j]) visit(j+1,slack-d);
        }
        return;
    }
    if(!((B[t]>>tag[i])&1)) {scan(j,i+1,b,slack,t,tail); return;}
    int a=row[i],low=floorv[j+1][i];
    if(a<b || a<low) return;
    if(a<cc[j] && a-b<=slack)
        scan(j,i+1,a+1,slack-a+b,t,tail);
    if(a==b) {
        for(int u=b-1;u>=max(low,b-1-slack);--u) {
            row[i]=u;
            scan(j,i+1,b,slack-b+u+1,t,tail);
        }
        row[i]=a;
    }
}

void visit(int j,int slack) {
    ++nodes; ++depths[j];
    if(j) ++roots[tag[0]];
    int nb[8]={};
    for(int t=0;t<8;++t)for(int u=0;u<8;++u)
        if((B[t]>>u)&1) nb[t]+=remn[u];

    // Verify conservation at EVERY column boundary, independently of
    // how the inverse recurrence charged its jumps and endpoints.
    int twice=0, cross=0, h=caps[j];
    for(int t=0;t<8;++t) twice+=remn[t]*(nb[t]-1);
    for(int i=0;i<j;++i) {h+=row[i];cross+=nb[tag[i]];}
    assert(twice%2==0 && slack==h-cross-twice/2 && slack>=0);

    if(j==33) {
        for(int i=0;i<33;++i) if(row[i]) return;
        assert(slack==0);
        ++solutions;
        printf("ORDER g%d ",g+1);
        for(int t:tag) printf("%d",t);
        puts(""); fflush(stdout);
        return;
    }
    int shortfall=0;
    for(int i=0;i<j;++i)
        if(row[i]>33-j || (shortfall+=max(0,row[i]-nb[tag[i]]))>slack) {
            ++futpr; return;
        }
    int last[33][8],futurecap[8];
    fill(futurecap,futurecap+8,6);
    for(int i=j-1;i>=0;--i)for(int t=0;t<8;++t) {
        last[i][t]=futurecap[t];
        if((B[t]>>tag[i])&1) futurecap[t]=min(futurecap[t],row[i]);
    }
    int rslots=0,need=0,pc[8]={};
    for(int i=0;i<j;++i) {
        rslots+=row[i]; need+=nb[tag[i]];
        int bound=rslots;
        for(int t=0;t<8;++t) {
            if((B[t]>>tag[i])&1) pc[t]=min(pc[t],row[i])+1;
            bound+=remn[t]*min(pc[t],last[i][t]);
        }
        if(need>bound) {++futpr; return;}
    }

    for(int t=0;t<8;++t) if(remn[t]) {
        tag[j]=t; --remn[t];
        int *lo=floorv[j+1];
        fill(lo,lo+j+1,0);
        bool fail=false;
        for(auto uv:bic) {
            int m=0,k=0;
            for(int u=0;u<8;++u) if((uv.second>>u)&1) m+=remn[u];
            if(!m) continue;
            for(int i=0;i<=j;++i) if((uv.first>>tag[i])&1) {
                lo[i]=max(lo[i],min(k,m)); ++k;
                if(lo[i]>(i==j?rc[j]:row[i])) {fail=true; break;}
            }
            if(fail) break;
        }
        if(fail) ++bicpr;
        else {
            int tail[34]; tail[j]=0;
            for(int i=j-1;i>=0;--i) tail[i]=tail[i+1]+((B[t]>>tag[i])&1);
            scan(j,0,0,slack,t,tail);
        }
        ++remn[t];
    }
}

int main() {
    for(int i=0;i<33;++i) {
        cc[i]=min({6,i,33-i}); rc[i]=min({6,i,32-i});
    }
    for(int i=32;i>=0;--i)caps[i]=caps[i+1]+cc[i]+rc[i];
    assert(caps[0]==318);
    for(int gg: {2,4,3,1,0}) {
        g=gg;
        int e2=0;
        for(int t=0;t<8;++t) {
            B[t]=255^R[g][t]; remn[t]=W[g][t];
            for(int u=0;u<8;++u) if((R[g][t]>>u)&1) e2+=W[g][t]*W[g][u];
        }
        room=e2/2-210;
        bic.clear();
        for(int x=1;x<256;++x) {
            int y=255,z=255;
            for(int t=0;t<8;++t) if((x>>t)&1) y&=B[t];
            if(!y)continue;
            for(int t=0;t<8;++t) if((y>>t)&1) z&=B[t];
            if(x==z) bic.push_back({x,y});
        }
        nodes=cells=bicpr=futpr=solutions=0;
        fill(roots,roots+8,0);fill(depths,depths+34,0);
        visit(0,room);
        printf("g%d red=%d slack=%d nodes=%llu cells=%llu bicpr=%llu futpr=%llu solutions=%llu\n",
            g+1,e2/2,room,(unsigned long long)nodes,(unsigned long long)cells,
            (unsigned long long)bicpr,(unsigned long long)futpr,(unsigned long long)solutions);
        printf("  first-type nodes:");for(U x:roots)printf(" %llu",(unsigned long long)x);
        printf("\n  depth nodes:");for(U x:depths)printf(" %llu",(unsigned long long)x);
        puts("");fflush(stdout);
    }
}
'''
print("replay source SHA256", sha256(src.encode("ascii")).hexdigest(), flush=True)
compiler = which("c++") or which("g++") or which("clang++")
assert compiler
with TemporaryDirectory(prefix="pentagon-five-complete-") as tmp:
    path = Path(tmp)
    (path/"replay.cpp").write_text(src)
    subprocess.run([compiler,"-std=c++17","-O3","-o",str(path/"replay"),str(path/"replay.cpp")],check=True)
    subprocess.run([str(path/"replay")],check=True,timeout=281)

w = tuple(map(int,"03030330300301111111422424424242"))
red = {(i,j) for i,j in combinations(range(len(w)),2) if (w[i]-w[j])%5 in (1,4)}
blue = set(combinations(range(len(w)),2))-red
tri = sum(all(e in red for e in combinations(c,2)) for c in combinations(range(len(w)),3))
p = dict.fromkeys(blue,1)
for r in range(2,14):
    if r%2:
        p = {(i,j):sum(p.get((i,b),0) for b in range(j+1,len(w))) for i,j in blue}
    else:
        p = {(i,j):sum(p.get((a,j),0) for a in range(i)) for i,j in blue}
print("32-vertex certificate: red edges, triangles, blue AP14:", len(red),tri,sum(p.values()))
```
