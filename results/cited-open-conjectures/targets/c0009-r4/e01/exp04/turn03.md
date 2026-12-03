```python
import itertools as it
import ctypes as ct
import shutil
import subprocess
import tempfile
from pathlib import Path
from collections import Counter
import numpy as np

# Exhaust a larger family than the fold: two positive runs per label, in
# arbitrary order. A partial word is obtained by deleting whole labels.
# If it already contains a forbidden red path, no reinsertion can fix it.
src = r'''
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <algorithm>
using std::max;
static int cap, limitHit, wt[8], ord[8], sol[32];
static long long calls, levels[9];
static clock_t stopAt;
static unsigned char red[8][8];
static bool passes(const unsigned char *w,int n){
    if(n<=cap) return true;
    unsigned char l[33],r[33];
    memset(l,1,sizeof l); memset(r,1,sizeof r);
    for(int d=1;d<n;d++){
        for(int i=0;i<n-d;i++){
            int a=l[i],b=r[i+1];
            if(red[w[i]][w[i+d]]){
                l[i]=max(a,b+1); r[i]=max(b,a+1);
                if(l[i]>cap || r[i]>cap) return false;
            }else r[i]=b;
        }
    }
    return true;
}
static bool dfs(int depth,const unsigned char *tok,const unsigned char *wid){
    if((++calls&4095)==0 && clock()>stopAt){limitHit=1;return false;}
    if(depth==8){
        int n=0;
        for(int i=0;i<16;i++)for(int k=0;k<wid[i];k++)sol[n++]=tok[i];
        return true;
    }
    int z=ord[depth], d=2*depth;
    unsigned char tt[16],vv[16],w[32];
    for(int i=0;i<=d;i++)for(int j=i+1;j<=d+1;j++){
        // Adjacent runs in a projection may be separated by a later insertion.
        if(depth==7 && j==i+1)continue;
        int k=0;
        for(int s=0;s<d+2;s++){
            if(s==i || s==j)tt[s]=z;
            else {tt[s]=tok[k]; vv[s]=wid[k++];}
        }
        if(depth==7){
            bool adjacent=false;
            for(int s=1;s<16;s++)if(tt[s]==tt[s-1])adjacent=true;
            if(adjacent)continue;
        }
        for(int b=1;b<wt[z];b++){
            vv[i]=b;vv[j]=wt[z]-b;
            int n=0;
            for(int s=0;s<d+2;s++)for(int q=0;q<vv[s];q++)w[n++]=tt[s];
            if(!passes(w,n))continue;
            levels[depth+1]++;
            if(dfs(depth+1,tt,vv))return true;
            if(limitHit)return false;
        }
    }
    return false;
}
extern "C" int run(int *weights,int *order,int cap_,double sec,
                    long long *counts,int *ans){
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
        int d=(i-j+8)%8;red[i][j]=(d!=1&&d!=4&&d!=7);
    }
    cap=cap_;limitHit=0;calls=0;memset(levels,0,sizeof levels);
    memcpy(wt,weights,sizeof wt);memcpy(ord,order,sizeof ord);
    stopAt=clock()+(clock_t)(sec*CLOCKS_PER_SEC);
    unsigned char t[16]={},v[16]={};
    bool hit=dfs(0,t,v);
    memcpy(counts,levels,sizeof levels);
    if(hit)memcpy(ans,sol,sizeof sol);
    return hit?1:limitHit?-1:0;
}
'''
blue = lambda a,b: (a-b)%8 in (1,4,7)
cliques = [s for s in it.combinations(range(8),3)
           if all(not blue(a,b) for a,b in it.combinations(s,2))]
def weights20():
    groups = Counter()
    for c in it.combinations_with_replacement(range(8),4):
        w = tuple(2+c.count(i) for i in range(8))
        if max(sum(w[i] for i in s) for s in cliques)>8:
            continue
        key = min(tuple(w[(a+sg*i)%8] for i in range(8))
                  for a in range(8) for sg in (-1,1))
        groups[key] += 1
    return groups
def choose_order(w):
    # Prefer a large, nearly complete red induced subgraph at each depth.
    def key(s):
        return (max((sum(w[i] for i in q) for q in cliques if set(q)<=set(s)),
                    default=0),
                sum(w[i] for i in s),
                -sum(w[i]*w[j] for i,j in it.combinations(s,2) if blue(i,j)))
    s = list(max(it.combinations(range(8),4),key=key))
    while len(s)<8:
        s.append(max(set(range(8))-set(s),key=lambda i:key(s+[i])))
    return s
groups=weights20()
print("20 clique-feasible total multiplicities",sum(groups.values()),
      "dihedral orbits",len(groups),flush=True)
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        lib=Path(td)/"test.so"
        subprocess.run([cc,"-std=c++14","-O3","-march=native","-shared","-fPIC",
                        "-x","c++","-","-o",str(lib)],input=src,text=True,check=True)
        run=ct.CDLL(str(lib)).run
        I=ct.c_int; D=ct.c_double; LL=ct.c_longlong
        run.argtypes=[ct.POINTER(I),ct.POINTER(I),I,D,ct.POINTER(LL),ct.POINTER(I)]
        def attempt(w,cap,seconds):
            order=choose_order(w)
            counts=(LL*9)(); ans=(I*32)()
            status=run((I*8)(*w),(I*8)(*order),cap,seconds,counts,ans)
            print("weights",''.join(map(str,w)),"insertion order",''.join(map(str,order)),
                  {0:"exhausted",1:"FOUND",-1:"partial"}[status],
                  "surviving nodes",list(counts)[1:],
                  "witness",''.join(map(str,list(ans)[:sum(w)])) if status==1 else "-",
                  flush=True)
            return status
        for w in groups:
            if attempt(w,8,min(24,118/len(groups)))==1: break
        attempt((4,)*8,13,105)
else:
    print("C++ unavailable; orbit data",list(groups.items()),flush=True)
```
