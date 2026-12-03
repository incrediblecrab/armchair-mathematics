```python
from pathlib import Path
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import subprocess, shutil

w = Path("/tmp/ap6_four_roots_piyni9vg")
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
using namespace std;
unsigned adj[12], seen;
int mate[12];
bool aug(int x) {
    for(unsigned a=adj[x]&~seen;a;a&=a-1) {
        int y=__builtin_ctz(a);
        if(seen>>y&1) continue;
        seen|=1u<<y;
        if(mate[y]<0 || aug(mate[y])) { mate[y]=x; return true; }
    }
    return false;
}
int main() {
    for(int n=10;n<=12;++n) {
        char fn[40]; sprintf(fn,"catalogue%d.bin",n);
        FILE *f=fopen(fn,"rb"); assert(f);
        unsigned long long hist[13]={};
        unsigned char buf[9];
        while(fread(buf,n==12?9:8,1,f)==1) {
            fill(adj,adj+n,0u);
            for(int j=1,k=0;j<n;++j) for(int i=0;i<j;++i,++k)
                if(buf[k/8]>>(k%8)&1) { adj[i]|=1u<<j; adj[j]|=1u<<i; }
            fill(mate,mate+n,-1); int m=0;
            for(int i=0;i<n;++i) { seen=0; m+=aug(i); }
            ++hist[m];
        }
        fclose(f);
        for(int m=0;m<=n;++m) if(hist[m]) printf("%d %d %llu\n",n,m,hist[m]);
    }
}
'''
(w/"matching.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","matching.cpp","-o","matching"],cwd=w,check=True)
rows=[tuple(map(int,l.split())) for l in subprocess.check_output([str(w/"matching")],cwd=w,text=True,timeout=140).splitlines()]
print("n, maximum matching size in bipartite red double cover, number of ordered masks:", rows,flush=True)
minmatch={n:min(m for nn,m,c in rows if nn==n) for n in (10,11,12)}
caps={}
for budget in (89,90):
    ub=[]
    for h in (6,7):
        # r has degree 6. Its 18 red neighbours have minimum global blue
        # degree h<=7 since 7*6+18*8>180. Pick one such v.
        # Their common red neighbours T have n>=17-h and are triangle-free.
        # Every red xy in T gives a K4 r,v,x,y, so d(x)+d(y)>=s-6-h.
        # Over a double-cover matching, each vertex is charged at most twice.
        m=min(minmatch[n] for n in range(17-h,13))
        b=6+3*h+2*(2*budget-7*6-18*h)//m
        ub.append(b)
        print("budget,h,min double-cover matching,upper bound on s:",budget,h,m,b)
    caps[budget]=max(ub)

res={}
for line in (w/"rooted.tsv").open():
    a,b,t,ri,rj,word,lo,hi=map(int,line.split())
    key=min(a,b),max(a,b),t
    old=res.get(key,(1000,-1))
    res[key]=min(lo,old[0]),max(hi,old[1])
masks=(1,2,4,8,3,5,9,6,10,12,7,11,13,14,15)
pairs=tuple(combinations(range(4),2))
P=tuple(permutations(range(4)))
maps=[tuple(masks.index(sum(1<<p[i] for i in range(4) if m>>i&1)) for m in masks) for p in P]

@lru_cache(None)
def comp(n,k):
    if k==1: return ((n,),)
    return tuple((i,)+u for i in range(n+1) for u in comp(n-i,k-1))

stats=defaultdict(Counter)
out=w/"profiles.tsv"
with out.open("w") as f:
    for s in range(26,max(caps.values())+1):
        for x in combinations_with_replacement(range(5),4):
            D=16-sum(x)
            stab=[p for p in maps if all(x[p[i]]==x[i] for i in range(4))]
            for q in range((s-26-D)//2+1):
                u=s-26-D-2*q
                t=21-sum(x)-u-q
                if t<0: continue
                for tr in comp(u,4):
                    for db in comp(t,6):
                        z=x+db+tr+(q,)
                        if any(tuple(z[k] for k in p[4:])<z[4:] for p in stab): continue
                        stats[s]["orbits"]+=1
                        d=tuple(sum(v for v,m in zip(z,masks) if m>>i&1) for i in range(4))
                        assert sum(d)==s and sum(z)==21
                        if min(d)<6: continue
                        stats[s]["degrees"]+=1
                        kk=[(x[i],x[j],b) for (i,j),b in zip(pairs,db)]
                        if any(k not in res for k in kk): continue
                        stats[s]["six_pairs"]+=1
                        degreefloor=sum((1+a)*b for a,b in zip(x,d))+6*(21-sum(x))
                        edgefloor=s+sum(a*(a-1)//2 for a in x)+sum(res[k][0] for k in kk)
                        ok=[E for E in (89,90) if s<=caps[E] and degreefloor<=2*E and edgefloor<=E]
                        if ok:
                            print(s,*z,*d,degreefloor,edgefloor,*ok,file=f)
                            for E in ok: stats[s][E]+=1
print("Canonical anchor profiles: s, all, min degree, six available rooted catalogues, survive at 89, survive at 90")
for s,c in sorted(stats.items()): print(s,*(c[k] for k in ("orbits","degrees","six_pairs",89,90)))
print("s=26 survivors (six double sizes in lexicographic anchor-pair order; four degrees; two floors; budgets)")
for l in out.open():
    v=list(map(int,l.split()))
    if v[0]==26: print(v[5:11],v[16:20],v[20:])
```
