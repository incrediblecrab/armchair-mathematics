```python
from pathlib import Path
import shutil
import subprocess
import tempfile

roots = sorted(p.parent for p in Path.cwd().glob("anchors23-*/anchor.hpp")
               if (p.parent / "prep.cpp").is_file())
work = roots[-1] if roots else Path(tempfile.mkdtemp(prefix="anchors23-", dir=".")).resolve()
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "C++ compiler unavailable"

header = r'''
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int L=19,Z=1<<L,M=Z-1,N=9*Z;
inline int pc(int z){return __builtin_popcount((unsigned)z);}
inline int wt(int i){return (1+(i%9/3==1))*(1+(i%3==1));}
static uint8_t cat[N],rankz[Z];
static int cut[Z][L+1];
static array<int,4> degree_[N];
inline bool conflict(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int b=0;b<L;++b){
        h+=((z>>b)&1)+((w>>b)&1)-1;
        D=max(D,h);
    }
    return D<i%9/3+j%9/3 || D+L-rankz[z]-rankz[w]<i%3+j%3;
}
inline void init(){
    for(int z=0;z<Z;++z){
        rankz[z]=pc(z);
        unsigned a=z;
        for(int k=0;k<=L;++k){cut[z][k]=z^a; a&=a-1;}
    }
    for(int z=0;z<Z;++z)for(int uv=0;uv<9;++uv){
        int i=9*z+uv,u=uv/3,v=uv%3;
        bool A=2-u+pc(z&255)>=6 && pc(z>>9)+v<=5;
        bool B=2-u+pc(z&1023)>=7 && pc(z>>11)+v<=4;
        cat[i]=A+2*B;
        if(conflict(i,i)){assert(!A&&!B);cat[i]=4;}
    }
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+rankz[z]+k-L)-1;
    if(d<0 || k>L-rankz[z]+d)return -1;
    // d may exceed 19. Taking more than all the ones means taking all of them.
    int avail=(M^z)|cut[z][min(d,(int)rankz[z])];
    return cut[avail][k];
}
'''
src = r'''
#include "anchor3.hpp"
#include <random>
static array<int,4> down[N];
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    init();
    long long sizes[5]={},weights[5]={},edges[4][4]={};
    for(int i=0;i<N;++i){
        int c=cat[i]; ++sizes[c]; weights[c]+=wt(i);
        if(c<4)down[i][c]=wt(i);
    }
    for(int c=0;c<5;++c)printf("category %d profiles %lld weight %lld\n",c,sizes[c],weights[c]);
    assert(weights[1]==356664 && weights[2]==356664 && weights[3]==867728);
    for(int r=0;r<L;++r)for(int z=Z-1;z>=0;--z){
        if(rankz[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1)) || (z&(b<<1)))continue;
        for(int uv=0;uv<9;++uv)for(int c=0;c<4;++c)
            down[9*z+uv][c]+=down[9*(z+b)+uv][c];
    }
    mt19937 gen(23102);
    for(int a=0;a<100000;++a){
        int i=gen()%N,j=gen()%N,z=j/9,k=rankz[z];
        int b=cap(i/9,i%9/3,i%3,j%9/3,j%3,k);
        bool in=b>=0;
        for(int h=1;in && h<=k;++h)
            if((cut[b][h]^cut[b][h-1])>(cut[z][h]^cut[z][h-1]))in=false;
        assert(in==conflict(i,j));
    }
    long long noneCommon=0,noExclusiveSide=0;
    vector<int> counts[4][4];
    for(int i=0;i<N;++i){
        if(cat[i]==4)continue;
        auto& row=degree_[i];
        for(int uv=0;uv<9;++uv)for(int k=0;k<=L;++k){
            int b=cap(i/9,i%9/3,i%3,uv/3,uv%3,k);
            if(b<0)continue;
            const auto& d=down[9*b+uv];
            for(int c=0;c<4;++c)row[c]+=d[c];
        }
        for(int c=0;c<4;++c){
            edges[cat[i]][c]+=(long long)wt(i)*row[c];
            counts[cat[i]][c].push_back(row[c]);
        }
        if(cat[i]==0){
            if(!row[3])noneCommon+=wt(i);
            if(!row[1]||!row[2])noExclusiveSide+=wt(i);
        }
    }
    for(int c=0;c<4;++c){
        printf("weighted conflict totals from %d:",c);
        for(int d=0;d<4;++d){
            assert(edges[c][d]==edges[d][c]);
            if((c&d)!=0)assert(edges[c][d]==0);
            printf(" %lld",edges[c][d]);
        }
        puts("");
        for(int d=0;d<4;++d)if(edges[c][d]){
            auto& v=counts[c][d];sort(v.begin(),v.end());
            printf("%d->%d neighbor weights min,p10,p50,p90,max: %d %d %d %d %d\n",
                   c,d,v.front(),v[v.size()/10],v[v.size()/2],v[v.size()*9/10],v.back());
        }
    }
    for(int trial=0;trial<8;++trial){
        int i;
        do{i=gen()%N;}while(cat[i]==4);
        array<int,4> ref{};
        for(int j=0;j<N;++j)if(cat[j]<4 && conflict(i,j))ref[cat[j]]+=wt(j);
        assert(ref==degree_[i]);
    }
    printf("outsider weight with zero common neighbors %lld; zero neighbors on an exclusive side %lld\n",
           noneCommon,noExclusiveSide);
    FILE* f=fopen("degrees.bin","wb");assert(f);
    assert(fwrite(degree_,sizeof(degree_[0]),N,f)==N);
    assert(fclose(f)==0);
    puts("100000 cap checks and 8 exhaustive four-category row checks passed");
}
'''
(work / "anchor3.hpp").write_text(header)
(work / "prep3.cpp").write_text(src)
print("workspace:", work, "prior workspace available:", bool(roots), flush=True)
subprocess.run([cc, "-O3", "-std=c++17", "prep3.cpp", "-o", "prep3"], cwd=work, check=True)
subprocess.run([str(work / "prep3")], cwd=work, check=True, timeout=250)
```
