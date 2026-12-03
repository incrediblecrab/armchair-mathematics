```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import shutil, subprocess

# Rebuild from definitions in this run; no dependence on previous temporary files.
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U low(int k){return (1u<<k)-1;}
U R[14],seen;
int mate[14],mn[14],lo[5][5][11],hi[5][5][11];
long long cnt[14],hist[14][14];
bool aug(int x){
    for(U q=R[x]&~seen;q;q&=q-1){
        int y=ct(q);
        if(seen>>y&1)continue;
        seen|=1u<<y;
        if(mate[y]<0||aug(mate[y])){mate[y]=x;return true;}
    }
    return false;
}
void visit(int,int,U,U);
void ext(int n,int blue,U active,U blocked,U red,U q){
    U all=low(n),b=all^red;
    if(!(blocked&(b&(b-1)))){
        U ab=b&active,nb=blocked|(ab?b&low(31-__builtin_clz(ab)):0);
        R[n]=red;
        for(U p=red;p;p&=p-1)R[ct(p)]|=1u<<n;
        visit(n+1,blue+pc(b),active|b,nb);
        for(U p=red;p;p&=p-1)R[ct(p)]&=all;
    }
    while(q){
        int i=ct(q);q&=q-1;
        ext(n,blue,active,blocked,red|(1u<<i),q&~R[i]);
    }
}
void visit(int n,int blue,U active,U blocked){
    ++cnt[n];
    if(n==13)return;
    if(n>=10){
        fill(mate,mate+n,-1);int m=0;
        for(int i=0;i<n;++i){seen=0;m+=aug(i);}
        mn[n]=min(mn[n],m);++hist[n][m];
    }
    for(int j=1;j<n;++j)for(U p=R[j]&low(j);p;p&=p-1){
        int i=ct(p),a=pc(R[j])-1,c=pc(R[i])-1;
        if(a>c)swap(a,c);
        if(c>4)continue;
        int t=n-2-a-c;
        int v=blue-(a+c+2*t)-a*(a-1)/2-c*(c-1)/2;
        assert(t>=0&&t<=10&&v>=0);
        lo[a][c][t]=min(lo[a][c][t],v);
        hi[a][c][t]=max(hi[a][c][t],v);
    }
    ext(n,blue,active,blocked,0,low(n));
}
int main(){
    fill(mn,mn+14,99);
    for(auto &a:lo)for(auto &c:a)fill(c,c+11,999);
    visit(0,0,0,0);
    assert(cnt[10]==3606865&&cnt[11]==288512&&cnt[12]==301&&cnt[13]==0);
    for(int n=10;n<=12;++n)for(int m=0;m<=n;++m)
        if(hist[n][m])printf("M %d %d %lld\n",n,m,hist[n][m]);
    for(int a=0;a<=4;++a)for(int c=a;c<=4;++c)for(int t=0;t<=10;++t)
        if(lo[a][c][t]<999)printf("R %d %d %d %d %d\n",a,c,t,lo[a][c][t],hi[a][c][t]);
}
'''
with TemporaryDirectory(prefix="root_profile_") as tmp:
    w=Path(tmp)
    (w/"calc.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","calc.cpp","-o","calc"],cwd=w,check=True)
    lines=subprocess.check_output([str(w/"calc")],cwd=w,text=True,timeout=235).splitlines()

match=defaultdict(list)
res={}
for l in lines:
    tag,*z=l.split()
    if tag=="M":
        n,m,count=map(int,z)
        match[n].append((m,count))
    else:
        a,c,t,lo,hi=map(int,z)
        res[a,c,t]=lo,hi
print("Red double-cover maximum matching histograms:",dict(match))
print("Root-pair local residual minima, each list indexed by double size, '-' means impossible:")
for a in range(5):
    for c in range(a,5):
        print((a,c),[res.get((a,c,t),("-",))[0] for t in range(11-a-c)])
caps={}
for E in (89,90):
    ub=[]
    for h in (6,7):
        m=min(min(x[0] for x in match[n]) for n in range(17-h,13))
        # Pick degree-six r, and v of minimum global blue degree h among
        # its 18 red neighbours. In their common red neighbourhood each
        # matched directed red xy has d(x)+d(y)>=s-6-h.
        ub.append(6+3*h+2*(2*E-7*6-18*h)//m)
    caps[E]=max(ub)
    print("minimum-anchor-sum cap, budget",E,"for h=6,7:",ub,flush=True)

masks=(1,2,4,8,3,5,9,6,10,12,7,11,13,14,15)
pairs=tuple(combinations(range(4),2))
maps=[tuple(masks.index(sum(1<<p[i] for i in range(4) if m>>i&1)) for m in masks)
      for p in permutations(range(4))]
@lru_cache(None)
def comp(n,k):
    if k==1:return ((n,),)
    return tuple((i,)+u for i in range(n+1) for u in comp(n-i,k-1))
stats=defaultdict(Counter)
print("s=26 retained profiles: doubles, anchor degrees, local edge floor, budgets")
for s in range(26,max(caps.values())+1):
    for x in combinations_with_replacement(range(5),4):
        D=16-sum(x)
        stab=[p for p in maps if all(x[p[i]]==x[i] for i in range(4))]
        for q in range((s-26-D)//2+1):
            u=s-26-D-2*q
            t=21-sum(x)-u-q
            if t<0:continue
            for tr in comp(u,4):
                for db in comp(t,6):
                    z=x+db+tr+(q,)
                    if any(tuple(z[k] for k in p[4:])<z[4:] for p in stab[1:]):continue
                    stats[s]["all"]+=1
                    d=tuple(sum(v for v,m in zip(z,masks) if m>>i&1) for i in range(4))
                    assert sum(d)==s and sum(z)==21
                    if min(d)<6:continue
                    stats[s]["degree"]+=1
                    kk=[(x[i],x[j],b) for (i,j),b in zip(pairs,db)]
                    if any(k not in res for k in kk):continue
                    stats[s]["pairs"]+=1
                    degfloor=sum((1+a)*b for a,b in zip(x,d))+6*(21-sum(x))
                    edgefloor=s+sum(a*(a-1)//2 for a in x)+sum(res[k][0] for k in kk)
                    ok=[E for E in (89,90) if s<=caps[E] and degfloor<=2*E and edgefloor<=E]
                    for E in ok:stats[s][E]+=1
                    if s==26 and ok:print(db,d,edgefloor,ok)
print("s, all orbits, degree-pass, pair-catalogue-pass, retained at 89, retained at 90")
for s,c in sorted(stats.items()):print(s,*(c[k] for k in ("all","degree","pairs",89,90)))
```
