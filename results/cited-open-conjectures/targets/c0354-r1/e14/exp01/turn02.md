```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="anchors23-", dir=".")).resolve()
cc = next((shutil.which(x) for x in ("g++", "clang++", "c++") if shutil.which(x)), None)
print("workspace:", work, "compiler:", cc, flush=True)
if not cc:
    raise RuntimeError("No C++ compiler; use the NumPy dominance transform on the next turn.")

header = r'''
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
constexpr int L=19, Z=1<<L, M=Z-1, N=9*Z;
inline int pc(int x){return __builtin_popcount((unsigned)x);}
inline int wt(int i){return (1+(i%9/3==1))*(1+(i%3==1));}
// 0: outside both; 1: A only; 2: B only; 3: common; 4: not self-compatible.
static uint8_t cat[N], rankz[Z];
static int cut[Z][20];
static array<int,4> degree_[N];
inline bool conflict(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int b=0;b<L;b++){
        h+=((z>>b)&1)+((w>>b)&1)-1;
        D=max(D,h);
    }
    return D<i%9/3+j%9/3 || D+L-rankz[z]-rankz[w]<i%3+j%3;
}
inline void init(){
    for(int z=0;z<Z;z++){
        rankz[z]=pc(z);
        int a=z;
        for(int k=0;k<=L;k++){cut[z][k]=z^a; a&=a-1;}
    }
    for(int z=0;z<Z;z++)for(int u=0;u<3;u++)for(int v=0;v<3;v++){
        int id=9*z+3*u+v;
        bool A=2-u+pc(z&255)>=6 && pc(z>>9)+v<=5;
        bool B=2-u+pc(z&1023)>=7 && pc(z>>11)+v<=4;
        cat[id]=A+2*B;
        if(conflict(id,id)){assert(!A&&!B);cat[id]=4;}
    }
}
// At fixed target end counts U,V and target rank k, the conflicting
// middle words form one principal prefix-dominance ideal (or the empty set).
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+rankz[z]+k-L)-1;
    if(d<0 || k>L-rankz[z]+d)return -1;
    return cut[(M^z)|cut[z][d]][k];
}
'''
src = r'''
#include "anchor.hpp"
#include <chrono>
#include <random>
static array<int,4> down[N];
int main(){
    init();
    long long sizes[5]={},weights[5]={},edges[4][4]={};
    for(int i=0;i<N;i++){
        int c=cat[i]; sizes[c]++; weights[c]+=wt(i);
        if(c<4)down[i][c]=wt(i);
    }
    for(int c=0;c<5;c++)printf("category %d profiles %lld weight %lld\n",c,sizes[c],weights[c]);
    assert(weights[1]==356664 && weights[2]==356664 && weights[3]==867728);
    // Move the first one left to its final position, then the second, etc.
    // Each dominated word contributes once irrespective of shift distance.
    for(int r=0;r<L;r++)for(int z=Z-1;z>=0;--z){
        if(rankz[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1)) || z&(b<<1))continue;
        for(int uv=0;uv<9;uv++)for(int c=0;c<4;c++)
            down[9*z+uv][c]+=down[9*(z+b)+uv][c];
    }
    int tested=0;
    mt19937 gen(23102);
    for(int a=0;a<50000;a++){
        int i=gen()%N,j=gen()%N,z=j/9,k=rankz[z];
        int b=cap(i/9,i%9/3,i%3,j%9/3,j%3,k);
        bool in=b>=0;
        for(int h=1;in && h<=k;h++)
            if((cut[b][h]^cut[b][h-1])>(cut[z][h]^cut[z][h-1]))in=false;
        assert(in==conflict(i,j));tested++;
    }
    int mind[4],maxd[4]={};fill(mind,mind+4,N*4);
    long long noneCommon=0,noExclusiveSide=0;
    for(int i=0;i<N;i++){
        if(cat[i]==4)continue;
        auto& row=degree_[i];
        for(int uv=0;uv<9;uv++)for(int k=0;k<=L;k++){
            int b=cap(i/9,i%9/3,i%3,uv/3,uv%3,k);
            if(b<0)continue;
            const auto& d=down[9*b+uv];
            for(int c=0;c<4;c++)row[c]+=d[c];
        }
        for(int c=0;c<4;c++)edges[cat[i]][c]+=(long long)wt(i)*row[c];
        if(cat[i]==0){
            if(!row[3])noneCommon+=wt(i);
            if(!row[1]||!row[2])noExclusiveSide+=wt(i);
            for(int c=0;c<4;c++){
                mind[c]=min(mind[c],row[c]); maxd[c]=max(maxd[c],row[c]);
            }
        }
    }
    for(int c=0;c<4;c++){
        printf("weighted conflict totals from %d:",c);
        for(int d=0;d<4;d++){
            assert(edges[c][d]==edges[d][c]);
            if((c&d)!=0)assert(edges[c][d]==0);
            printf(" %lld",edges[c][d]);
        }
        puts("");
    }
    for(int c=0;c<4;c++)printf("outsider conflict weight into %d range %d..%d\n",c,mind[c],maxd[c]);
    printf("outsider weight with no common neighbor %lld; with no neighbor on at least one exclusive side %lld; cap checks %d\n",noneCommon,noExclusiveSide,tested);
    FILE* f=fopen("degrees.bin","wb");assert(f);
    assert(fwrite(degree_,sizeof(degree_[0]),N,f)==N);
    assert(fclose(f)==0);
}
'''
(work / "anchor.hpp").write_text(header)
(work / "prep.cpp").write_text(src)
subprocess.run([cc, "-O3", "-std=c++17", "prep.cpp", "-o", "prep"], cwd=work, check=True)
subprocess.run([str(work / "prep")], cwd=work, check=True, timeout=240)
```
