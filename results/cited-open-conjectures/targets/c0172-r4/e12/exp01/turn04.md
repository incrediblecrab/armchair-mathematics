```python
from pathlib import Path
import subprocess

subprocess.run(["./parents", "17"], check=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using U=uint64_t;
struct Plane {
    uint8_t d[18]{},a[18][18]{};
    bool read(FILE* f,int n){
        if(fread(d,1,n,f)!=size_t(n)){assert(feof(f));return false;}
        for(int i=0;i<n;i++)if(fread(a[i],1,d[i],f)!=d[i])abort();
        return true;
    }
};
struct DiskData {
    int id[18][18],ends[48],m=0;
    U inc[18]{},rim[18]{},ban[48]{};
    DiskData(const Plane& g,int n){
        for(int v=0;v<n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j];if(w<v)continue;
            int k=m++;id[v][w]=id[w][v]=k;
            inc[v]|=1ull<<k;inc[w]|=1ull<<k;ends[k]=(1<<v)|(1<<w);
        }
        assert(m==3*n-6);
        for(int v=0;v<n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j],x=g.a[v][(j+1)%g.d[v]];
            int a=id[v][w],b=id[v][x],c=id[w][x];
            rim[v]|=1ull<<c;
            if(v<w && v<x){
                U tri=(1ull<<a)|(1ull<<b)|(1ull<<c);
                ban[a]|=tri;ban[b]|=tri;ban[c]|=tri;
            }
        }
    }
    bool cover(int todo,U avail){
        if(!todo)return true;
        U options=0;int best=100;
        for(int vs=todo;vs;vs&=vs-1){
            U a=inc[__builtin_ctz(vs)]&avail;
            int d=__builtin_popcountll(a);
            if(!d)return false;
            if(d<best){best=d;options=a;if(d==1)break;}
        }
        for(int pass=0;pass<2;pass++)for(U s=options;s;s&=s-1){
            int k=__builtin_ctzll(s);
            if(((ends[k]&todo)!=ends[k])!=pass)continue;
            if(cover(todo&~ends[k],avail&~ban[k]))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    int n=atoi(argv[1]);
    char file[64];sprintf(file,"parents%d.bin",n);auto f=fopen(file,"rb");assert(f);
    sprintf(file,"holes%d.bin",n);auto o=fopen(file,"wb");assert(o);
    Plane g;long long total=0,holes=0,hist[18]{};
    auto tic=chrono::steady_clock::now();
    while(g.read(f,n)){
        DiskData d(g,n);uint32_t missing=0;
        for(int v=0;v<n;v++){
            U avail=((1ull<<d.m)-1)&~(d.inc[v]|d.rim[v]);
            if(!d.cover(((1<<n)-1)^(1<<v),avail)){
                missing|=1u<<v;holes++;hist[g.d[v]]++;
            }
        }
        fwrite(&missing,sizeof(missing),1,o);total+=n;
    }
    fclose(f);fclose(o);
    printf("order=%d deletions=%lld certified_by_nonrim_cover=%lld remaining=%lld remaining_by_rim_length:",
        n,total,total-holes,holes);
    for(int k=0;k<18;k++)if(hist[k])printf(" %d:%lld",k,hist[k]);
    printf(" seconds=%.2f\n",chrono::duration<double>(chrono::steady_clock::now()-tic).count());
}
'''
Path("covers.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", "covers.cpp", "-o", "covers"], check=True)
for n in (16, 17, 18):
    subprocess.run(["./covers", str(n)], check=True)
```
