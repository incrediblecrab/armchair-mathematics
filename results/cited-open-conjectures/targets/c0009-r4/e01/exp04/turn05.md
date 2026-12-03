```python
import ctypes as C
import itertools as it
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
import numpy as np

v = np.arange(8)
red = ~np.isin((v[:, None] - v) % 8, (1, 4, 7))

# For a periodic word, retain the two anchored optima and the unrestricted
# optimum at every possible starting phase of an interval of the current length.
def periodic_certificate(w):
    w = np.array(w)
    p = len(w)
    l = np.ones(p, dtype=int)
    r = l.copy()
    f = l.copy()
    seen, values = {}, []
    for n in range(2, 40*24+1):
        e = red[w, np.roll(w, 1-n)]
        b = np.roll(r, -1)
        l, r = np.maximum(l, (b+1)*e), np.maximum(b, (l+1)*e)
        f = np.maximum.reduce((f, np.roll(f, -1), l, r))
        if n % 40:
            continue
        x = np.concatenate((l, r, f))
        t = n//40
        values.append(int(f[0]))
        key = tuple(x-x[0])
        if key in seen:
            s, old = seen[key]
            return s, t-s, int(x[0])-old, values
        seen[key] = (t, int(x[0]))
    raise AssertionError("no additive period found")

seeds = [(0,)+s for s in it.permutations(range(1,8))
         if s < tuple(-x % 8 for x in s)
         and all(not red[x,y] for x,y in zip((0,)+s, ((0,)+s)[::-1]))]
certs = [periodic_certificate(w) for w in seeds]
lower = all(g >= 30*q and all(m >= 30*t-2 for t,m in enumerate(vals,1))
            for s,q,g,vals in certs)
sharp = [w for w,(s,q,g,vals) in zip(seeds,certs)
         if g == 30*q and all(m == 30*t-2 for t,m in enumerate(vals,1))]
print("h=1 additive periods (first t, period in t, gain):",
      sorted(Counter((s,q,g) for s,q,g,_ in certs).items()),
      "all >= 30t-2:", lower, "always attaining:", sharp[:2], flush=True)

src = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <ctime>
static int h,cap,runmax,ord[8],ans[32],timed;
static int hint[32],hsize;
static long long tried,levels[9];
static clock_t deadline;
static unsigned char red[8][8];
static bool passes(const unsigned char*w,int n){
    if(n<=cap)return true;
    unsigned char l[33],r[33];memset(l,1,sizeof l);memset(r,1,sizeof r);
    for(int d=1;d<n;d++)for(int i=0;i<n-d;i++){
        int a=l[i],b=r[i+1];
        if(red[w[i]][w[i+d]]){
            l[i]=std::max(a,b+1);r[i]=std::max(b,a+1);
            if(l[i]>cap||r[i]>cap)return false;
        }else r[i]=b;
    }
    return true;
}
static bool dfs(int depth,const unsigned char*w,int n,bool sym);
static bool child(int depth,unsigned char*t,int m,bool sym){
    if((++tried&16383)==0 && clock()>deadline){timed=1;return false;}
    if(sym)for(int i=0;i<m/2;i++)if(t[i]!=t[m-1-i]){
        if(t[i]>t[m-1-i])return false;
        sym=false;break;
    }
    if(!passes(t,m))return false;
    levels[depth+1]++;
    return dfs(depth+1,t,m,sym);
}
struct Move {int i,j,b,rank;};
static bool dfs(int depth,const unsigned char*w,int n,bool sym){
    if(depth==8){
        for(int i=0;i<n;i++)ans[i]=w[i];
        return true;
    }
    const int z=ord[depth],m=n+h;
    unsigned char t[32];
    if(runmax==2){
        // Insert into gaps of the expanded projection, not the run sequence:
        // a single current run is allowed to be split by a later insertion.
        int runs[8]={},cut[33],hi=-100,hj=-100,hb=0;
        for(int i=0;i<n;i++)if(i==0||w[i]!=w[i-1])runs[w[i]]++;
        for(int i=0;i<=n;i++)cut[i]=(i && i<n && w[i]==w[i-1])?w[i]:-1;
        if(hsize){
            int k=0;
            for(int i=0;i<hsize;i++){
                int x=hint[i];
                if(x==z){
                    if(hi<0)hi=k;
                    hj=k;if(k==hi)hb++;
                }else for(int d=0;d<depth;d++)if(x==ord[d]){k++;break;}
            }
        }
        Move moves[1700];int nm=0;
        for(int i=0;i<=n;i++){
            if(cut[i]>=0 && runs[cut[i]]>=2)continue;
            for(int j=i;j<=n;j++){
                if(i!=j && cut[j]>=0 && (runs[cut[j]]>=2 || cut[j]==cut[i]))continue;
                int first=(i==j?h:1),last=(i==j?h:h-1);
                for(int b=first;b<=last;b++)
                    moves[nm++]={i,j,b,std::abs(i-hi)+std::abs(j-hj)+std::abs(b-hb)};
            }
        }
        if(hsize)std::sort(moves,moves+nm,[](Move a,Move b){return a.rank<b.rank;});
        for(int k=0;k<nm;k++){
            Move a=moves[k];int i=a.i,j=a.j,b=a.b;
            memcpy(t,w,i);memset(t+i,z,b);memcpy(t+i+b,w+i,j-i);
            memset(t+j+b,z,h-b);memcpy(t+j+h,w+j,n-j);
            if(child(depth,t,m,sym))return true;
            if(timed)return false;
        }
    }else{
        uint64_t end=uint64_t(1)<<m, mask=(uint64_t(1)<<h)-1;
        while(mask<end){
            int j=0;
            for(int i=0;i<m;i++)t[i]=((mask>>i)&1)?z:w[j++];
            if(child(depth,t,m,sym))return true;
            if(timed)return false;
            uint64_t u=mask&-mask,v=mask+u;
            mask=v+(((v^mask)/u)>>2);
        }
    }
    return false;
}
extern "C" int run(int hh,int cc,int rr,int*o,int*guide,int ng,double sec,
                   long long*ns,long long*nt,int*result){
    h=hh;cap=cc;runmax=rr;timed=0;tried=0;hsize=ng;
    memcpy(ord,o,sizeof ord);memcpy(hint,guide,ng*sizeof(int));
    memset(levels,0,sizeof levels);
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
        int d=(i-j+8)%8;red[i][j]=(d!=1&&d!=4&&d!=7);
    }
    deadline=clock()+(clock_t)(sec*CLOCKS_PER_SEC);
    unsigned char empty[1]={};
    bool hit=dfs(0,empty,0,true);
    memcpy(ns,levels,sizeof levels);*nt=tried;
    if(hit)memcpy(result,ans,8*h*sizeof(int));
    return hit?1:timed?-1:0;
}
'''

# Independently count increasing injections for the two path orientations,
# by the order k of the path. Length-one states have one anchored vertex.
def check(text):
    w = list(map(int,text))
    n = len(w)
    l = [[1]+[0]*n for _ in w]
    r = [a.copy() for a in l]
    counts = [Counter(), Counter()]
    for d in range(n):
        if d:
            nl, nr = [], []
            for i in range(n-d):
                a, b = l[i], r[i+1]
                e = int(red[w[i],w[i+d]])
                nl.append([1]+[a[k]+e*b[k-1] for k in range(1,n+1)])
                nr.append([1]+[b[k]+e*a[k-1] for k in range(1,n+1)])
            l,r = nl,nr
        for c,vec in zip(counts,(l[-1],r[0])):
            c.update({k+1:x for k,x in enumerate(vec) if x})
    M = max(max(c) for c in counts)
    tri = sum(not any(red[w[i],w[j]] for i,j in it.combinations(s,2))
              for s in it.combinations(range(n),3))
    print("word",text,"red maximum",M,"orientation counts at max",
          [c[M] for c in counts],"blue triangles",tri,flush=True)
    return M

for text in ("41771647666320235005","01146653726371220554",
             "42224442771776660555111600033353"):
    check(text)

with tempfile.TemporaryDirectory() as td:
    lib = Path(td)/"test.so"
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++14","-O3","-march=native","-shared","-fPIC",
                    "-x","c++","-","-o",str(lib)],input=src,text=True,check=True)
    I,L = C.c_int,C.c_longlong
    run=C.CDLL(str(lib)).run
    run.argtypes=[I,I,I,C.POINTER(I),C.POINTER(I),I,C.c_double,
                  C.POINTER(L),C.POINTER(L),C.POINTER(I)]
    deadline=time.monotonic()+253
    def attempt(h,cap,runs,sec,guide=""):
        order=[0,1,3,6,4,2,5,7]
        levels,tried,out=(L*9)(),L(),(I*32)()
        sec=min(sec,deadline-time.monotonic())
        if sec<=0: return -1
        status=run(h,cap,runs,(I*8)(*order),(I*32)(*map(int,guide)),len(guide),
                   sec,levels,C.byref(tried),out)
        print("h",h,"N",8*h,"cap",cap,"run limit",runs,
              {0:"exhausted",1:"FOUND",-1:"partial"}[status],"tried",tried.value,
              "levels",list(levels)[1:],flush=True)
        if status==1:
            assert check(''.join(map(str,list(out)[:8*h])))<=cap
        return status

    # A red alternating k-path in W lifts to a red alternating mk-path in W^m.
    # In each outer pair of copies use its k selected indices increasingly
    # on the left and decreasingly on the right, interleaved from the
    # path's starting side. The labels trace the path and its reverse.
    # Thus ruling out a short base optimum rules out every repetition t.
    attempt(2,6,2,12)      # unrestricted balanced 16-letter words
    s32=attempt(4,13,2,95) # includes unsplit labels, unlike the earlier test
    attempt(3,9,3,50)      # unrestricted balanced 24-letter words
    if s32==0:
        attempt(4,14,2,150,"42224442771776660555111600033353")
```
