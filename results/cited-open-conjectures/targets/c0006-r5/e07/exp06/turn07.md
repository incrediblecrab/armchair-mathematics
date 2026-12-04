```python
import itertools as I
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
import networkx as nx

# Continue the same N=30 reconstruction without a small-support assumption:
# the remaining 4..7 true twin classes in X have positive weights summing
# to 6 or 7. A particularly strong filter applies if the maximum edge
# degree sum is 23. Then degree-12 vertices are independent, hence number
# at most 12. Total degree deficit <=18 forces EXACTLY 12 such vertices
# and all other vertices have degree 11. In particular the 12 vertices
# of A=N(degree-12 anchor) all have degree exactly 11.
start=time.monotonic()
atlas=nx.graph_atlas_g()
jobs=[]
for r in range(4,8):
    for k,H in enumerate(atlas):
        if len(H)!=r or any(nx.triangles(H).values()):continue
        g=tuple(sum(1<<j for j in H[i]) for i in range(r))
        for b in (12,11):
            x=18-b
            if r>x:continue
            ws=set()
            for c in I.combinations(range(1,x),r-1):
                z=(0,)+c+(x,)
                ws.add(tuple(y-t for t,y in zip(z,z[1:])))
            if len(ws)>1:
                perms=[tuple(p[i] for i in range(r)) for p in
                       nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
                ws={min(tuple(w[i] for i in p) for p in perms) for w in ws}
            nm=sum(not any(s>>i&1 and s&g[i] for i in range(r)) for s in range(1<<r))
            for w in sorted(ws):
                jobs.append((r,b,nm,k,g,w))
jobs.sort(key=lambda t:(t[0],t[2],t[1],t[3],t[5]))
print("weighted X instances (r,|B|):",sorted(Counter((a,b) for a,b,*_ in jobs).items()),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstring>
using namespace std;
using clk=chrono::steady_clock;
int r,b,F,g[8],wx[8],xd[8],base,mass[128],nearx[128],M[128],nm;
int A[12],B[12],da[8],db[8],hit[128],cover[128],maxb[128],typ[128],nt;
int cost[128],amax[128],amin[128],exmin[8],exmax[8],uc[128],ac[12];
int distinctA[12],nA,distinctB[12],nB,hw[32],hg[32],v,id;
long long nodes,acomp,bcomp,hits; bool timed;
clk::time_point endt;
bool stop(){
    ++nodes;
    if((nodes&2047)==0 && clk::now()>=endt)timed=true;
    return timed;
}
bool bigind(unsigned m,int need){
    if(need<=0)return true;
    int total=0,j=-1,best=-1;
    for(unsigned z=m;z;z&=z-1){
        int i=__builtin_ctz(z);total+=hw[i];
        int d=__builtin_popcount(m&hg[i]);
        if(d>best){best=d;j=i;}
    }
    if(total<need)return false;
    if(!best)return true;
    unsigned rest=m^(1u<<j);
    return bigind(rest&~hg[j],need-hw[j]) || bigind(rest,need);
}
void finish(){
    ++bcomp;
    for(int i=0;i<r;i++)if(db[i]<exmin[i])return;
    for(int i=0;i<nA;i++)if(ac[i]<amin[i])return;
    nB=0;
    for(int j=0;j<b;j++)if(!j||B[j]!=B[j-1])distinctB[nB++]=B[j];
    v=r+nA+nB;
    for(int i=0;i<r;i++){hg[i]=g[i];hw[i]=wx[i];}
    for(int i=r;i<v;i++){hg[i]=0;hw[i]=0;}
    auto edge=[](int i,int j){hg[i]|=1<<j;hg[j]|=1<<i;};
    for(int i=0;i<nA;i++){
        int s=distinctA[i];hw[r+i]=count(A,A+12,s);
        for(int z=s;z;z&=z-1)edge(r+i,__builtin_ctz(z));
    }
    for(int j=0;j<nB;j++){
        int t=distinctB[j],jj=r+nA+j;hw[jj]=count(B,B+b,t);
        for(int z=t;z;z&=z-1)edge(jj,__builtin_ctz(z));
        for(int i=0;i<nA;i++)if(!(distinctA[i]&t))edge(r+i,jj);
    }
    int dg[32]={},twice=0;
    for(int i=0;i<v;i++){
        for(int z=hg[i];z;z&=z-1)dg[i]+=hw[__builtin_ctz(z)];
        twice+=dg[i]*hw[i];
        if(dg[i]>12)return;
        for(int j=0;j<i;j++){
            if(hg[i]==hg[j])return;
            if(!(hg[i]>>j&1) && !(hg[i]&hg[j]))return;
            if((hg[i]>>j&1) && dg[i]+dg[j]>12+b)return;
        }
    }
    if(twice<342 || bigind((1u<<v)-1,13))return;
    if(++hits<=2){
        printf("H %d %d %d",id,twice/2,v);
        for(int i=0;i<v;i++)printf(" %d",hg[i]);
        for(int i=0;i<v;i++)printf(" %d",hw[i]);puts("");
    }
}
void sideB(int j,int first,int budget){
    if(stop())return;
    if(j==b){finish();return;}
    int rem=b-j;
    if(first>=nt || budget<rem*maxb[first])return;
    for(int i=0;i<r;i++)if(db[i]+rem<exmin[i])return;
    for(int i=0;i<nA;i++)if(ac[i]+rem<amin[i])return;
    for(int h=first;h<nt;h++){
        int t=typ[h];
        if(cost[t]>budget || (t && uc[t]>=12-hit[t]))continue;
        bool ok=true;
        for(int z=t;z;z&=z-1){int i=__builtin_ctz(z);if(db[i]>=exmax[i]){ok=false;break;}}
        if(!ok)continue;
        if(b==11)for(int i=0;i<nA;i++)if((distinctA[i]&t)&&ac[i]>=amax[i]){ok=false;break;}
        if(!ok)continue;
        for(int z=t;z;z&=z-1)++db[__builtin_ctz(z)];
        for(int i=0;i<nA;i++)ac[i]+=!!(distinctA[i]&t);
        ++uc[t];B[j]=t;sideB(j+1,h,budget-cost[t]);--uc[t];
        for(int i=0;i<nA;i++)ac[i]-=!!(distinctA[i]&t);
        for(int z=t;z;z&=z-1)--db[__builtin_ctz(z)];
        if(timed)return;
    }
}
void doneA(int inc){
    ++acomp;
    int budget=base+inc+12*b-171;
    if(budget<0)return;
    nt=0;int all=0;
    for(int i=0;i<r;i++){
        exmax[i]=12-xd[i]-da[i];exmin[i]=max(1,(b==11?11:0)-xd[i]-da[i]);
        if(exmin[i]>exmax[i])return;
    }
    for(int h=0;h<nm;h++){
        int t=M[h],miss=0,u=0;
        for(int i=0;i<12;i++)if(A[i]&t)++miss;else u|=A[i];
        hit[t]=miss;
        if(miss<mass[t])return; // A disjoint from t, together with t, is independent
        cost[t]=miss-mass[t];
        if(cost[t]>budget || (b==11 && cost[t]>1) || (t|nearx[t]|u)!=F)continue;
        if(t && miss>=12)continue;
        typ[nt++]=t;all|=t;
    }
    if(all!=F || !nt || typ[0]!=0)return;
    nA=0;
    for(int j=0;j<12;j++)if(!j||A[j]!=A[j-1]){
        int s=A[j],m=nA++;
        distinctA[m]=s;amax[m]=mass[s];
        amin[m]=max(0,mass[s]+b-12);
        if(b==11)amin[m]=amax[m]; // every A vertex has degree 11
        if(amin[m]>0 && !(all&s))return;
    }
    int low=99;
    for(int h=nt-1;h>=0;--h){low=min(low,cost[typ[h]]);maxb[h]=low;}
    B[0]=0;sideB(1,0,budget);
}
void sideA(int j,int first,int inc){
    if(stop())return;
    if(base+inc+(12-j)*mass[M[nm-1]]+12*b<171)return;
    if(j==12){doneA(inc);return;}
    for(int h=first;h<nm;h++){
        int s=M[h];bool ok=true;
        for(int z=s;z;z&=z-1){int i=__builtin_ctz(z);if(da[i]+xd[i]>=11){ok=false;break;}}
        if(!ok)continue;
        for(int z=s;z;z&=z-1)++da[__builtin_ctz(z)];
        A[j]=s;sideA(j+1,h,inc+mass[s]);
        for(int z=s;z;z&=z-1)--da[__builtin_ctz(z)];
        if(timed)return;
    }
}
int main(){
    int ms;
    while(scanf("%d%d%d%d",&id,&r,&b,&ms)==4){
        for(int i=0;i<r;i++)if(scanf("%d",g+i)!=1)return 2;
        for(int i=0;i<r;i++)if(scanf("%d",wx+i)!=1)return 2;
        F=(1<<r)-1;base=0;nm=0;
        for(int s=0;s<=F;s++){
            nearx[s]=mass[s]=0;
            for(int z=s;z;z&=z-1){int i=__builtin_ctz(z);nearx[s]|=g[i];mass[s]+=wx[i];}
            if(!(s&nearx[s]))M[nm++]=s;
        }
        stable_sort(M,M+nm,[](int s,int t){return mass[s]<mass[t];});
        for(int i=0;i<r;i++){xd[i]=mass[g[i]];base+=xd[i]*wx[i];}
        base/=2;nodes=acomp=bcomp=hits=0;timed=false;
        memset(da,0,sizeof da);memset(db,0,sizeof db);memset(ac,0,sizeof ac);memset(uc,0,sizeof uc);
        endt=clk::now()+chrono::milliseconds(ms);A[0]=0;sideA(1,0,0);
        printf("D %d %d %lld %lld %lld %lld\n",id,timed,nodes,acomp,bcomp,hits);fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp);(p/"r.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-mpopcnt","-std=c++17",
                    str(p/"r.cc"),"-o",str(p/"r")],check=True)
    results={};examples={};topologies={}
    def run(ids,ms):
        inp="".join(" ".join(map(str,(i,jobs[i][0],jobs[i][1],ms,*jobs[i][4],*jobs[i][5])))+"\n" for i in ids)
        res=subprocess.run([str(p/"r")],input=inp,text=True,capture_output=True,check=True)
        for line in res.stdout.splitlines():
            tag,i,*rest=line.split();i=int(i);rest=list(map(int,rest))
            if tag=="D":results[i]=rest
            else:
                e,v=rest[:2];g=rest[2:2+v];w=rest[2+v:]
                key=(jobs[i][0],jobs[i][1],v,e)
                if key not in examples:examples[key]=(i,g,w)
    # First cover all residual sizes. Then finish open size-four cases,
    # with a reproducible mask order; a timeout is never an exclusion.
    for r in range(4,8):
        ids=[j for j,x in enumerate(jobs) if x[0]==r]
        run(ids,max(12,min(220,12000//len(ids))))
    print("first sweep",sorted(Counter((jobs[i][0],t[0]) for i,t in results.items()).items()),flush=True)
    for r in range(4,8):
        todo=[i for i in sorted(results) if jobs[i][0]==r and results[i][0]]
        if not todo:continue
        if time.monotonic()-start>=260:break
        remaining=260-(time.monotonic()-start)
        ms=max(20,min(15000,int(1000*remaining*(0.78 if r==4 else 0.48)/len(todo))))
        for k in range(0,len(todo),12):
            if time.monotonic()-start>263:break
            run(todo[k:k+12],ms)
        print("after rerun r",r,sorted(Counter((jobs[i][1],t[0]) for i,t in results.items() if jobs[i][0]==r).items()),flush=True)
    for r in range(4,8):
        for b in (11,12):
            ids=[i for i in results if jobs[i][:2]==(r,b)]
            if not ids:continue
            done=[i for i in ids if not results[i][0]]
            unresolved=[(jobs[i][3],jobs[i][5]) for i in ids if results[i][0]]
            print("r,b",r,b,"closed/total",len(done),len(ids),
                  "closed nodes,A tables,B leaves,accepted rooted tables",
                  tuple(sum(results[i][j] for i in done) for j in (1,2,3,4)),
                  "positive open cases",sum(results[i][4]>0 for i in ids if results[i][0]),
                  "first open",unresolved[:3],flush=True)
    print("observed (r,b,core order,edges) from first two hits per case",sorted(examples),flush=True)
    for key,(i,g,w) in list(sorted(examples.items()))[:6]:
        print("example",key,"X atlas/weights",jobs[i][3],jobs[i][5],"red masks",g,"weights",w)
```
