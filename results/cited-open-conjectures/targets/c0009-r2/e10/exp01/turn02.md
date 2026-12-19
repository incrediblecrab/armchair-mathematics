```python
import itertools
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

using B = unsigned char;
using V = B __attribute__((vector_size(32)));
using W = std::array<B,64>;
using U = unsigned long long;
static constexpr int size[5]={6,7,6,7,6};
static constexpr B label[5]={17,3,6,12,24}; // intersect iff red
static U tried[5],complete[5],no_capacity[5],seeds;
static int last_seed=-1,current_seed=-1;
static auto start=std::chrono::steady_clock::now();
static long seconds(){return std::chrono::duration_cast<std::chrono::seconds>(
    std::chrono::steady_clock::now()-start).count();}
static inline V load(const B* p){ V x; std::memcpy(&x,p,32); return x; }
static inline bool fits(const W& w,int n){
    if(n<=13) return true;
    const V s=load(w.data());
    V l=(s^s)+1,r=l;
    for(int d=1;d<n;d++){
        V y=__builtin_shufflevector(l,l,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                          17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
        V red=((s&load(w.data()+d))!=0);
        V xl=(r+1)&red,yr=(y+1)&red;
        l=(y>xl)?y:xl;
        r=(r>yr)?r:yr;
        if(d>=13 && (l[0]>13 || r[n-1-d]>13)) return false;
    }
    return true;
}
static void stats(const char* status){
    std::printf("%s seconds=%ld seeds_completed=%llu last_mask=%d current_mask=%d",
        status,seconds(),seeds,last_seed,current_seed);
    for(int h=2;h<5;h++) std::printf(" | class%d trials=%llu full=%llu cap_fails=%llu",
        h,tried[h],complete[h],no_capacity[h]);
    std::puts(""); std::fflush(stdout);
}
static unsigned tick=0;
static inline void check_time(){
    if((++tick&1048575)==0 && seconds()>=262){stats("PARTIAL");std::exit(0);}
}
static inline W ins(const W& w,int n,int pos,int k,B v){
    W t=w;
    std::memmove(t.data()+pos+k,t.data()+pos,n-pos);
    std::memset(t.data()+pos,v,k);
    return t;
}
static void layer(const W&,int,int);
struct Gaps{
    int n,h,cap[34]{},tail[35]{};
    void walk(const W& w,int g,int used){
        if(used==size[h]){
            complete[h]++;
            layer(w,n+used,h+1);
            return;
        }
        if(g>n || used+tail[g]<size[h]) return;
        int low=std::max(0,size[h]-used-tail[g+1]);
        if(!low) walk(w,g+1,used);
        for(int k=std::max(1,low); k<=std::min(size[h]-used,cap[g]); k++){
            W v=ins(w,n+used,g+used,k,label[h]);
            if(used){check_time();tried[h]++;if(!fits(v,n+used+k)) break;}
            walk(v,g+1,used+k);
        }
    }
};
static void layer(const W& w,int n,int h){
    if(h==5){
        std::printf("HIT ");
        for(int j=0;j<n;j++)
            for(int i=0;i<5;i++) if(w[j]==label[i]) std::printf("%d",i);
        std::puts("");stats("WITNESS");std::exit(0);
    }
    Gaps g; g.n=n;g.h=h;
    for(int j=n;j>=0;j--){
        for(int k=1;k<=size[h];k++){
            check_time();tried[h]++;
            if(!fits(ins(w,n,j,k,label[h]),n+k)) break;
            g.cap[j]=k;
        }
        g.tail[j]=g.tail[j+1]+g.cap[j];
    }
    if(g.tail[0]<size[h]){no_capacity[h]++;return;}
    g.walk(w,0,0);
}
int main(int argc,char** argv){
    int lo=argc>1?std::atoi(argv[1]):0;
    for(int m=lo;m<(1<<13);m++) if(__builtin_popcount(m)==size[0]){
        int rev=0;
        for(int j=0;j<13;j++) rev|=((m>>j)&1)<<(12-j);
        if(m>rev) continue; // reversing the final order exchanges the two forbidden paths
        W w{};
        for(int j=0;j<13;j++) w[j]=label[((m>>j)&1)?0:1];
        current_seed=m;
        layer(w,13,2);
        last_seed=m;seeds++;
        if(seeds%100==0) stats("progress");
    }
    stats(lo?"COMPLETE_SUFFIX":"EXHAUSTED_C5");
}
"""
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/"run.cpp").write_text(src)
    cc = shutil.which("clang++") or shutil.which("g++")
    exe = str(path/"run")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17",
                    str(path/"run.cpp"), "-o", exe], check=True)
    proc = subprocess.Popen([exe], stdout=subprocess.PIPE, text=True)
    for line in proc.stdout:
        print(line, end="", flush=True)
        if line.startswith("HIT "):
            w = tuple(map(int, line.split()[1]))
            assert sorted(w) == sorted([0]*6+[1]*7+[2]*6+[3]*7+[4]*6)
            n = len(w)
            blue = {(i,j) for i,j in itertools.combinations(range(n),2)
                    if (w[i]-w[j]) % 5 in (2,3)}
            mask = sum(1 << bit for bit,ij in enumerate(itertools.combinations(range(n),2))
                       if ij in blue)
            L, R = {}, {}
            for d in range(n):
                for i in range(n-d):
                    j = i+d
                    if not d:
                        L[i,j] = R[i,j] = 1
                    else:
                        x, y = R[i,j-1], L[i+1,j]
                        L[i,j], R[i,j] = ((y,x) if (i,j) in blue else
                                           (max(y,x+1),max(x,y+1)))
            triangles = sum((i,j) in blue and (i,k) in blue and (j,k) in blue
                            for i,j,k in itertools.combinations(range(n),3))
            print("blue mask",hex(mask),"blue edges",len(blue),
                  "max ranks L,R",max(L.values()),max(R.values()),
                  "blue triangles",triangles,"/",math.comb(n,3), flush=True)
            assert triangles == 0 and max(max(L.values()),max(R.values())) <= 13
    assert proc.wait() == 0
```
