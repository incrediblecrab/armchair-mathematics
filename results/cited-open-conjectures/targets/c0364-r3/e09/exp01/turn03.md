```python
import itertools, pathlib, shutil, subprocess, tempfile
import numpy as np

P = [(i,j) for i in range(8) for j in range(8-i)]
I = [p for p in P if min(*p,7-sum(p)) > 0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
N = [{(i+a,j+b) for a,b in D if (i+a,j+b) in P} for i,j in P]
R, edges = [], {}
for k,p in enumerate(P):
    for q in sorted(N[k]):
        if q <= p: continue
        uv = N[k] & N[P.index(q)]
        if len(uv) != 2: continue
        row = np.zeros(36,dtype=int)
        row[[k,P.index(q)]] = 1
        row[[P.index(u) for u in uv]] = -1
        edges[p,q] = len(R)
        R.append(row)
R = np.array(R)
A = R[:,[P.index(p) for p in I]]
E = np.array([[edges[tuple(sorted(((i,j),(i+a,j+b))))] for a,b in D] for i,j in I])
assert A.shape == (63,15)
for e in E:
    assert np.array_equal(R[e[0]]-R[e[3]],R[e[2]]-R[e[5]])
    assert np.array_equal(R[e[0]]-R[e[3]],R[e[4]]-R[e[1]])
W = []
for perm in itertools.permutations(range(3)):
    def tr(p):
        t = (*p,7-sum(p))
        return t[perm[0]],t[perm[1]]
    W.append([3**I.index(tr(p)) for p in I])
data = " ".join(map(str,np.concatenate([A.ravel(),E.ravel(),np.ravel(W)])))

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
const int p=65521, total=14348907;
const U ALL=(U(1)<<63)-1;
int A[63][15], E[15][6], W[6][15], invp[p], res[63], dmod[15];
U cols[15], tri[15][2], one[15][6];
long long nodes=0, badrank=0, hit=0;
unordered_set<U> seen;
inline int pc(U x){return __builtin_popcountll(x);}
bool full(U z) {
    if(pc(z)<15) return false;
    for(U c:cols) if(!(c&z)) return false;
    // Hadamard: every 15-row determinant has absolute value <= 2^15 < p.
    uint32_t base[15][15]={}, r[15];
    unsigned piv=0;
    while(z) {
        int i=__builtin_ctzll(z); z&=z-1;
        for(int j=0;j<15;j++) r[j]=A[i][j]<0?p-1:A[i][j];
        for(int k=0;k<15;k++) if(r[k]) {
            if(!(piv&(1u<<k))) {
                uint32_t f=invp[r[k]];
                for(int j=k+1;j<15;j++) base[k][j]=r[j]*f%p;
                piv|=1u<<k;
                if(piv==32767) return true;
                break;
            }
            uint32_t f=p-r[k];
            for(int j=k+1;j<15;j++)
                if(base[k][j]) r[j]=(r[j]+f*base[k][j])%p;
        }
    }
    return false;
}
bool visit(U pos,bool root) {
    if(!seen.insert(pos).second) return false;
    ++nodes;
    if(!root && !full(ALL^pos)) {++badrank; return false;}
    U a=0,b=0;
    int score=-1;
    auto clause=[&](U x,U y) {
        x&=~pos; y&=~pos;
        if(!x || !y) return;
        int n=pc(x),m=pc(y),v=8*min(n,m)+max(n,m);
        if(v>score) {score=v; a=x; b=y;}
    };
    for(int v=0;v<15;v++) {
        if(dmod[v]) clause(tri[v][0],tri[v][1]);
        for(int e=0;e<6;e++) if(pos&one[v][e])
            clause(one[v][(e+3)%6],tri[v][e%2]);
    }
    if(score<0) {hit=pos; return true;}
    return visit(pos|a,false) || visit(pos|b,false);
}
int main() {
    for(int i=0;i<63;i++) for(int j=0;j<15;j++) {
        if(scanf("%d",&A[i][j])!=1) return 2;
        if(A[i][j]) cols[j]|=U(1)<<i;
    }
    for(int v=0;v<15;v++) for(int e=0;e<6;e++) {
        if(scanf("%d",&E[v][e])!=1) return 2;
        one[v][e]=U(1)<<E[v][e]; tri[v][e%2]|=one[v][e];
    }
    for(auto &row:W) for(int &x:row) if(scanf("%d",&x)!=1) return 2;
    invp[1]=1;
    for(int i=2;i<p;i++) invp[i]=p-int(int64_t(p/i)*invp[p%i]%p);
    vector<char> marked(total);
    int reps=0,rankpass=0,nlive=0,livepatterns=0,last=0;
    vector<int> live;
    auto start=chrono::steady_clock::now();
    for(int id=1;id<total;id++) {
        if(marked[id]) continue;
        int r[15],x=id,orbit=0;
        for(int &v:r) {v=x%3; x/=3;}
        for(auto &w:W) {
            int g=0,h=0;
            for(int j=0;j<15;j++) {g+=w[j]*r[j]; h+=w[j]*((3-r[j])%3);}
            for(int k:{g,h}) if(!marked[k]) {marked[k]=1; ++orbit;}
        }
        ++reps; last=id;
        U pos=0;
        for(int i=0;i<63;i++) {
            int v=0;
            for(int j=0;j<15;j++) v+=A[i][j]*r[j];
            res[i]=(v+12)%3;
            if(res[i]) pos|=U(1)<<i;
        }
        if(full(ALL^pos)) {
            ++rankpass;
            for(int v=0;v<15;v++) dmod[v]=(res[E[v][0]]!=res[E[v][3]]);
            seen.clear();
            if(visit(pos,true)) {++nlive; livepatterns+=orbit; live.push_back(id);}
        }
        if(reps%4096==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>240) break;
    }
    printf("reps %d /1200885, last representative %d, initial full rank %d /179431\n",reps,last,rankpass);
    printf("balance-support survivors %d orbits = %d signed/oriented patterns; branch nodes %lld, deficient nodes %lld\n",
           nlive,livepatterns,nodes,badrank);
    printf("survivor codes (up to 150):");
    for(int i=0;i<min(150,int(live.size()));i++) printf(" %d",live[i]);
    printf("\nseconds %.2f\n",chrono::duration<double>(chrono::steady_clock::now()-start).count());
}
'''
with tempfile.TemporaryDirectory() as td:
    wd = pathlib.Path(td)
    (wd/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","s.cpp","-o","s"],cwd=wd,check=True)
    subprocess.run(["./s"],input=data,text=True,cwd=wd,check=True)
```
