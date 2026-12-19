```python
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

# 0..4 are ordinary types; 5=u, 6=v, 7=x.
def red(a, b):
    if 7 in (a, b):
        return (b if a == 7 else a) in (3, 5, 6)
    return {a, b} != {5, 6} and (a % 5 - b % 5) % 5 in (1, 4)

def certificate(w, target):
    n = len(w)
    @cache
    def finish(lo, hi, prev, left, need):
        if not need:
            return 1
        if hi - lo + 1 < need:
            return 0
        if left:
            return sum(finish(j+1, hi, j, False, need-1)
                       for j in range(lo, hi-need+2) if not red(w[prev], w[j]))
        return sum(finish(lo, j-1, j, True, need-1)
                   for j in range(lo+need-1, hi+1) if not red(w[prev], w[j]))
    return (sum(red(a,b) for a,b in combinations(w,2)),
            sum(red(a,b) and red(b,c) and red(a,c) for a,b,c in combinations(w,3)),
            sum(finish(i+1,n-1,i,False,target-1) for i in range(n-target+1)))

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <random>
#include <string>
using W=std::array<int,40>;
using namespace std;
static bool blue[8][8];
static int n;
static double energy(const W& w,double b) {
    // Weighted sum of all nonempty left-first traversals, by edge count.
    double col[40]={},sum=0;
    for(int i=0;i<n;i++){
        double row=0;
        for(int j=n-1;j>i;j--) if(blue[w[i]][w[j]]){
            double odd=b*(1+row), even=b*col[j];
            col[j]+=odd; row+=even; sum+=odd+even;
        }
    }
    return log(sum)/log(b);
}
static pair<int,uint64_t> exact(const W& w,int target) {
    uint64_t d[40][40]={};
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) d[i][j]=blue[w[i]][w[j]];
    int longest=2;
    uint64_t atTarget=0;
    for(int t=3;t<=n;t++){
        uint64_t s=0;
        if(t%2){
            for(int j=1;j<n;j++){
                uint64_t a=0;
                for(int i=0;i<j;i++){
                    auto old=d[i][j]; d[i][j]=blue[w[i]][w[j]]?a:0;
                    a+=old; s+=d[i][j];
                }
            }
        } else {
            for(int i=0;i<n;i++){
                uint64_t a=0;
                for(int j=n-1;j>i;j--){
                    auto old=d[i][j]; d[i][j]=blue[w[i]][w[j]]?a:0;
                    a+=old; s+=d[i][j];
                }
            }
        }
        if(!s)break;
        longest=t;
        if(t==target)atTarget=s;
    }
    return {longest,atTarget};
}
extern "C" void search(int m,int seconds,int seed,char *out,uint64_t *stats){
    n=5*m+3;
    int target=2*m+2;
    for(int a=0;a<8;a++)for(int b=0;b<8;b++){
        int d=(a%5-b%5+5)%5;
        bool r=(d==1||d==4)&&!(min(a,b)==5&&max(a,b)==6);
        if(max(a,b)==7){int c=min(a,b);r=c==3||c==5||c==6;}
        blue[a][b]=!r;
    }
    mt19937 gen(seed);
    auto ri=[&](int k){return int(gen()%k);};
    auto real=[&](){return (double(gen())+0.5)/4294967296.;};
    W init{},best{};
    string s="030303303003561111114224274424242";
    for(int i=0;i<33;i++)init[i]=s[i]-'0';
    if(m==7){
        int sz=33;
        for(int a=0;a<5;a++){
            auto pos=find(init.begin(),init.begin()+sz,a);
            move_backward(pos,init.begin()+sz,init.begin()+sz+1); *pos=a; sz++;
        }
    }
    best=init;
    auto bestKey=exact(best,target);
    auto start=chrono::steady_clock::now();
    uint64_t trials=0,runs=0;
    while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<seconds
          &&bestKey.second){
        W w=(runs%4==0)?init:best;
        if(runs%4==1)shuffle(w.begin(),w.begin()+n,gen);
        if(runs%4==2)for(int k=0;k<4;k++)swap(w[ri(n)],w[ri(n)]);
        double bases[]={3.,8.,25.,100.};
        double b=bases[(runs/4+runs)%4];
        double e=energy(w,b),lo=e;
        W winner=w;
        const int steps=9000;
        double temp=.46,decay=exp(log(.003/temp)/steps);
        for(int k=0;k<steps;k++,temp*=decay){
            W v=w;
            int i=ri(n),j=ri(n),op=ri(12);
            if(i>j)swap(i,j);
            if(i==j)continue;
            if(op<3){if(w[i]==w[j])continue;swap(v[i],v[j]);}
            else if(op<7){
                int h=(op%2)?i+1:j;
                rotate(v.begin()+i,v.begin()+h,v.begin()+j+1);
            } else if(op<9)reverse(v.begin()+i,v.begin()+j+1);
            else if(op<11)rotate(v.begin()+i,v.begin()+i+1+ri(j-i),v.begin()+j+1);
            else {j=i+1;if(w[i]==w[j])continue;swap(v[i],v[j]);}
            if(v==w)continue;
            trials++;
            double f=energy(v,b);
            if(f<=e||real()<exp((e-f)/temp)){w=v;e=f;}
            if(e<lo){lo=e;winner=w;}
        }
        auto key=exact(winner,target);
        if(key<bestKey){bestKey=key;best=winner;}
        runs++;
    }
    for(int i=0;i<n;i++)out[i]='0'+best[i];
    out[n]=0; stats[0]=runs;stats[1]=trials;stats[2]=bestKey.first;stats[3]=bestKey.second;
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"s.cpp").write_text(src)
    cc = next((shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x)), None)
    if not cc:
        print("No C++ compiler; native order search not run.")
    else:
        subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(p/"s.cpp"),
                        "-o",str(p/"s.so")], check=True)
        search = ctypes.CDLL(str(p/"s.so")).search
        search.argtypes = [ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_char_p,
                           ctypes.POINTER(ctypes.c_uint64)]
        search.restype = None
        for m in (6,7):
            buf = ctypes.create_string_buffer(45)
            data = (ctypes.c_uint64 * 4)()
            search(m,88,43621+m,buf,data)
            w = tuple(map(int,buf.value.decode()))
            assert Counter(w) == {**dict.fromkeys(range(5),m),5:1,6:1,7:1}
            edges,tri,paths = certificate(w,2*m+2)
            assert (edges,tri,paths) == (5*m*m+5*m+2,0,data[3])
            print("m, unrestricted restarts, moves scored, best longest, target copies:",
                  m,*data,flush=True)
            print("word, independent (red edges, triangles, blue target copies):",
                  buf.value.decode(), (edges,tri,paths),flush=True)
            if paths == 0:
                break
```
