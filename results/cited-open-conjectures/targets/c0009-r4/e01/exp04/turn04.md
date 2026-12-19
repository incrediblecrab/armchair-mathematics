```python
import ctypes as ct
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
import sympy as sp

blue = lambda a, b: (a-b) % 8 in (1, 4, 7)
tri = [q for q in it.combinations(range(8), 3)
       if all(not blue(i, j) for i, j in it.combinations(q, 2))]
A = sp.Matrix([[int(i in q) for i in range(8)] for q in tri])
assert A.shape == (8, 8) and all(sum(A[:, i]) == 3 for i in range(8))
inv = A.inv()

# Every word of length 20 with maximum <=8 has total slack 8*8-3*20
# across its eight red template triangles. Include absent labels.
groups = Counter()
for extra in it.combinations_with_replacement(range(8), 4):
    v = inv * sp.Matrix([8-extra.count(i) for i in range(8)])
    if any(x < 0 or x.q != 1 for x in v):
        continue
    w = tuple(map(int, v))
    key = min(tuple(w[(a+s*i) % 8] for i in range(8))
              for a in range(8) for s in (-1, 1))
    groups[key] += 1
print("unrestricted N=20 clique-feasible multiplicities", sum(groups.values()),
      "orbits", len(groups), flush=True)

src = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <ctime>
static int weight[8], ord[8], num, cap, timeout, answer[32];
static long long tried, levels[9];
static clock_t stopAt;
static uint8_t red[8][8];

static bool passes(const uint8_t *w,int n){
    if(n<=cap)return true;
    uint8_t l[33],r[33];
    memset(l,1,sizeof l);memset(r,1,sizeof r);
    for(int d=1;d<n;d++){
        for(int i=0;i<n-d;i++){
            int a=l[i],b=r[i+1];
            if(red[w[i]][w[i+d]]){
                l[i]=std::max(a,b+1);r[i]=std::max(b,a+1);
                if(l[i]>cap || r[i]>cap)return false;
            }else r[i]=b;
        }
    }
    return true;
}

static bool dfs(int depth,const uint8_t *old,int n,bool reversible){
    if(depth==num){
        for(int i=0;i<n;i++)answer[i]=old[i];
        return true;
    }
    uint8_t w[32];
    int z=ord[depth], k=weight[z], m=n+k;
    uint64_t end=uint64_t(1)<<m, mask=(uint64_t(1)<<k)-1;
    while(mask<end){
        if((++tried&16383)==0 && clock()>stopAt){timeout=1;return false;}
        uint64_t b=mask;
        int off=0, j=0;
        while(b){
            int pos=__builtin_ctzll(b);
            memcpy(w+off,old+j,pos-off);
            j+=pos-off;w[pos]=z;off=pos+1;
            b &= b-1;
        }
        memcpy(w+off,old+j,m-off);
        bool sym=reversible, canonical=true;
        if(sym){
            for(int i=0;i<m/2;i++)if(w[i]!=w[m-1-i]){
                canonical=w[i]<w[m-1-i];sym=false;break;
            }
        }
        if(canonical && passes(w,m)){
            levels[depth+1]++;
            if(dfs(depth+1,w,m,sym))return true;
            if(timeout)return false;
        }
        uint64_t u=mask&-mask,v=mask+u;
        mask=v+(((v^mask)/u)>>2);
    }
    return false;
}
extern "C" int run(int *wt,int *o,int count,int threshold,double sec,
                   long long *nodes,long long *examined,int *ans){
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
        int d=(i-j+8)%8;red[i][j]=(d!=1&&d!=4&&d!=7);
    }
    memcpy(weight,wt,sizeof weight);memcpy(ord,o,count*sizeof(int));
    num=count;cap=threshold;timeout=0;tried=0;memset(levels,0,sizeof levels);
    stopAt=clock()+(clock_t)(sec*CLOCKS_PER_SEC);
    uint8_t empty[1]={};
    bool found=dfs(0,empty,0,true);
    memcpy(nodes,levels,sizeof levels);*examined=tried;
    if(found)memcpy(ans,answer,sizeof answer);
    return found?1:timeout?-1:0;
}
'''

def order(w):
    active = tuple(i for i, v in enumerate(w) if v)
    def quality(s):
        qs = [sum(w[i] for i in q) for q in tri if set(q) <= set(s)]
        n = sum(w[i] for i in s)
        # Tight cliques force the most pruning. Among ties favor a dense
        # red test on a small number of distinct projected words.
        return (max(qs, default=0), sum(x >= 8 for x in qs), n,
                -sum(w[i]*w[j] for i,j in it.combinations(s,2) if blue(i,j)),
                math.prod(math.factorial(w[i]) for i in s))
    s = list(max(it.combinations(active, min(4,len(active))), key=quality))
    while len(s) < len(active):
        s.append(max(set(active)-set(s), key=lambda i: quality(s+[i])))
    return s

with tempfile.TemporaryDirectory() as td:
    lib = Path(td)/"test.so"
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++14","-O3","-march=native","-shared","-fPIC",
                    "-x","c++","-","-o",str(lib)], input=src,text=True,check=True)
    run = ct.CDLL(str(lib)).run
    I, LL = ct.c_int, ct.c_longlong
    run.argtypes = [ct.POINTER(I),ct.POINTER(I),I,I,ct.c_double,
                    ct.POINTER(LL),ct.POINTER(LL),ct.POINTER(I)]
    deadline = time.monotonic()+225
    partial = []
    items = sorted(groups, key=lambda w: (sum(i>0 for i in w), -max(w), w))
    def attempt(w, secs):
        o = order(w)
        nodes, tried, ans = (LL*9)(), LL(), (I*32)()
        status = run((I*8)(*w),(I*len(o))(*o),len(o),8,max(.015,secs),
                     nodes,ct.byref(tried),ans)
        print("weights",''.join(map(str,w)),{0:"exhausted",1:"FOUND",-1:"partial"}[status],
              "insertions",tried.value, "survivors",list(nodes)[1:len(o)+1],
              "word",''.join(map(str,list(ans)[:20])) if status==1 else "-",flush=True)
        return status
    for i,w in enumerate(items):
        status = attempt(w,min(24,(deadline-time.monotonic())/(len(items)-i)))
        if status==1:
            break
        if status==-1:
            partial.append(w)
    else:
        if partial and deadline-time.monotonic()>1:
            retry = partial
            partial = []
            for i,w in enumerate(retry):
                status = attempt(w,(deadline-time.monotonic())/(len(retry)-i))
                if status==1:
                    break
                if status==-1:
                    partial.append(w)
        print("remaining partial",partial,flush=True)
```
