```python
import os, shutil, subprocess
from pathlib import Path
import numpy as np

work = Path("/tmp/hive7thirds-l0w4cth1")
s = np.load(work/"screen.npz")
t = np.load(work/"rank.npz")
assert int(t["done"]) == len(s["ids"])
P = [tuple(p) for p in s["P"].tolist()]
I = [P[i] for i in s["ii"]]
R = s["R"]
A = R[:,s["ii"]]
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
edge = {tuple(np.flatnonzero(row==1)): k for k,row in enumerate(R)}
stars = [[edge[tuple(sorted([P.index((i,j)),P.index((i+a,j+b))]))]
          for a,b in dirs] for i,j in I]
with (work/"support.in").open("w") as f:
    np.savetxt(f,A,"%d")
    np.savetxt(f,stars,"%d")
    np.savetxt(f,t["surv"],"%d")

# Six cyclic slacks at a vertex satisfy s0-s3 = s2-s5 = s4-s1.
# If this difference is nonzero modulo 3, an entire alternating triple
# must be positive. Also, if an edge is positive, either its opposite
# is positive or its own entire alternating triple is positive.
# Branch only on forced positives; a deficient remaining rank kills
# every lift above that node, regardless of boundary size or slack.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_set>
using namespace std;
using U=uint64_t;
const int p=65521;
const U ALL=(U(1)<<63)-1;
int A[63][15], E[15][6], invp[p], res[63], dmod[15];
U cols[15], tri[15][2], one[15][6];
long long nodes=0, badrank=0, leaves=0;
unordered_set<U> seen;
U hit=0;
bool full(U z) {
    if (__builtin_popcountll(z)<15) return false;
    for (U c:cols) if (!(c&z)) return false;
    // Each row has Euclidean norm <=2. Every maximal minor has
    // absolute value <=2^15 < p, so rank mod p detects full Q-rank exactly.
    uint32_t base[15][15]={}, r[15];
    unsigned piv=0;
    while(z) {
        int i=__builtin_ctzll(z); z&=z-1;
        for(int j=0;j<15;j++) r[j]=A[i][j]<0?p-1:A[i][j];
        for(int k=0;k<15;k++) if(r[k]) {
            if (!(piv&(1u<<k))) {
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
bool visit(U pos, bool root) {
    if (!seen.insert(pos).second) return false;
    ++nodes;
    if(!root && !full(ALL^pos)) { ++badrank; return false; }
    U a=0,b=0;
    int score=-1;
    auto clause=[&](U x,U y) {
        x&=~pos; y&=~pos;
        if(!x || !y) return;
        int n=__builtin_popcountll(x),m=__builtin_popcountll(y);
        int v=8*min(n,m)+max(n,m);
        if(v>score) {score=v; a=x; b=y;}
    };
    for(int v=0;v<15;v++) {
        if(dmod[v]) clause(tri[v][0],tri[v][1]);
        for(int e=0;e<6;e++) if(pos&one[v][e])
            clause(one[v][(e+3)%6],tri[v][e%2]);
    }
    if(score<0) {hit=pos; ++leaves; return true;}
    return visit(pos|a,false) || visit(pos|b,false);
}
int main(int argc,char**argv) {
    ifstream in("support.in");
    for(int i=0;i<63;i++) for(int j=0;j<15;j++) {
        in>>A[i][j]; if(A[i][j]) cols[j]|=U(1)<<i;
    }
    for(int v=0;v<15;v++) for(int e=0;e<6;e++) {
        in>>E[v][e]; one[v][e]=U(1)<<E[v][e]; tri[v][e%2]|=one[v][e];
    }
    invp[1]=1;
    for(int i=2;i<p;i++) invp[i]=p-int(int64_t(p/i)*invp[p%i]%p);
    int skip=atoi(argv[1]), id, n=0, nlive=0, r[15];
    for(int i=0;i<skip;i++) if(!(in>>id)) return 3;
    ofstream out("support.live",skip?ios::app:ios::out);
    auto start=chrono::steady_clock::now();
    while(in>>id) {
        int x=id;
        for(auto &v:r) {v=x%3; x/=3;}
        U pos=0;
        for(int i=0;i<63;i++) {
            int v=0;
            for(int j=0;j<15;j++) v+=A[i][j]*r[j];
            res[i]=(v+12)%3;
            if(res[i]) pos|=U(1)<<i;
        }
        for(int v=0;v<15;v++) dmod[v]=(res[E[v][0]]-res[E[v][3]]+3)%3;
        seen.clear();
        if(visit(pos,true)) {out<<id<<" "<<hit<<"\n"; ++nlive;}
        ++n;
        if(n%128==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>215) break;
    }
    ofstream ck("support.done"); ck<<(skip+n)<<"\n";
    cout<<"Processed "<<n<<", cumulative "<<skip+n
        <<"; support survivors in batch "<<nlive<<"; branch nodes "<<nodes
        <<"; rank-deficient leaves "<<badrank<<"; viable leaves "<<leaves<<"\n";
}
'''
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert compiler, "C++ compiler unavailable"
(work/"support.cpp").write_text(src)
subprocess.run([compiler,"-O3","-std=c++17","support.cpp","-o","support"],cwd=work,check=True)
subprocess.run(["./support","0"],cwd=work,check=True)
with (work/"support.live").open() as f:
    print("First surviving (residue code, first possible positive support):",
          [l.strip() for _,l in zip(range(12),f)])
```
