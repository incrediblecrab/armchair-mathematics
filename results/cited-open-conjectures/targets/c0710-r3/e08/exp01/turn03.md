```python
import os, sys, json, time, subprocess, shutil
from collections import Counter
from itertools import combinations
from math import gcd, isqrt

sys.path.insert(0, os.getcwd())
print("Saved inputs:", {p: os.path.isfile(p) for p in
      ("moblib.py", "mob57_models.json", "mob57_cuts.json")}, flush=True)
import moblib as ml

if not os.path.isfile("mob57_models.json"):
    records = []
    for i,j,k in combinations(range(1,57),3):
        a,b = k*(j-i),j*(k-i)
        s = ml.squarepart(gcd(a,b))
        u,v = a//s**2,b//s**2
        P = ml.F(j*k,s*s),ml.F(-i*j*k,s**3)
        R = P
        o = 0
        for n in range(2,9):
            R = ml.add(R,P,u,v)
            if R is None:
                o = n
                break
            if R[0].denominator != 1:
                break
        records.append((i,j,k,u,v,o))
    json.dump(records,open("mob57_models.json","w"))

cuts,stats,winners = ml.fourcuts()
json.dump(cuts,open("mob57_cuts.json","w"))
print("Descent products, weighted by placements:",stats)
print("Impossible anchored four-shapes / placements:",len(cuts),sum(57-k for i,j,k in cuts))
print("Rank-zero shapes with witnesses:",len(winners),winners[:12],flush=True)

freq = Counter()
for i,j,k,u,v,o in json.load(open("mob57_models.json")):
    if not o:
        freq[u,v] += 57-k
for (u,v),cnt in freq.most_common(10):
    print("Frequent infinite-order class; placements, (u,v), best descent:",
          cnt,(u,v),ml.rankbd(u,v))
sys.stdout.flush()

src = r'''
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <chrono>
using M=uint64_t;
static M ban[57][57][57];
static int sel[13];
static FILE *out;
static unsigned long long hits,nodes;
static inline int pop(M x){return __builtin_popcountll(x);}
static void dfs(int depth,M cand){
    ++nodes;
    int need=13-depth, cnt=pop(cand);
    while(cnt>=need){
        M b=cand&-cand;
        int n=__builtin_ctzll(b);
        cand^=b; --cnt;
        sel[depth]=n;
        if(need==1){
            M m=0;
            for(int j=0;j<13;++j)m|=M(1)<<sel[j];
            if(fwrite(&m,sizeof m,1,out)!=1)std::abort();
            ++hits;continue;
        }
        M c=cand;
        for(int j=1;j<depth && c;++j)
            for(int i=0;i<j;++i)c&=~ban[sel[i]][sel[j]][n];
        if(pop(c)>=need-1)dfs(depth+1,c);
    }
}
int main(int argc,char**argv){
    int i,j,k;
    while(scanf("%d %d %d",&i,&j,&k)==3)
        for(int a=0;a+k<=56;++a)
            ban[a][a+i][a+j]|=M(1)<<(a+k);
    int s=atoi(argv[1]);
    out=fopen(argv[2],"wb"); if(!out)return 2;
    sel[0]=0;sel[1]=s;
    dfs(2,(M(1)<<57)-(M(1)<<(s+1)));
    if(fclose(out))return 3;
    printf("%d %llu %llu\n",s,hits,nodes);
}
'''
open("mobdfs.cpp","w").write(src)
subprocess.run([shutil.which("g++"),"-O3","-mpopcnt","-std=c++17","mobdfs.cpp","-o","mobdfs"],check=True)
cuttext = "".join("%d %d %d\n"%tuple(c) for c in cuts)
open("mobcuts.txt","w").write(cuttext)
start=time.monotonic()
done=[]
for s in range(1,46):
    fn=f"mob-surv-{s}.bin"
    if time.monotonic()-start>125:
        break
    try:
        r=subprocess.run(["./mobdfs",str(s),fn+".partial"],input=cuttext,text=True,
                         capture_output=True,check=True,timeout=100)
    except subprocess.TimeoutExpired:
        os.remove(fn+".partial")
        print("Timer stopped within second-index slice",s,flush=True)
        break
    os.replace(fn+".partial",fn)
    done.append(tuple(map(int,r.stdout.split())))
print("Completed anchored four-cut survivor slices (second index, 13-sets, DFS nodes):",
      done,"seconds",round(time.monotonic()-start,1))
```
