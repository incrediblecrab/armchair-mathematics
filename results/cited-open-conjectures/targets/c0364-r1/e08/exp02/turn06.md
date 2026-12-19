```python
import itertools as it
import subprocess, tempfile
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

# Project every binary-gap seed, not just seeds with all Weyl slacks <=1.
# For each support compute the least sufficient margin away from the
# chosen unit facet. The target's own positive gaps have NO upper bound.
@lru_cache(None)
def lr2(A,B,C):
    if any(a>c for a,c in zip(A,C)): return 0
    cells=[(r,k) for r in range(len(C)) for k in reversed(range(A[r],C[r]))]
    used=[0]*len(B); T={}
    def rec(t):
        if t==len(cells): return 1
        r,k=cells[t]; z=0
        for l in range(1+T.get((r-1,k),-1),1+min(r,T.get((r,k+1),r))):
            if used[l]==B[l] or (l and used[l]==used[l-1]): continue
            used[l]+=1; T[r,k]=l; z+=rec(t+1); used[l]-=1; del T[r,k]
            if z>=2: return 2
        return z
    return rec(0)

horn=[]
for r in range(1,8):
    S=list(it.combinations(range(8),r))
    P={s:tuple(reversed([u-h for h,u in enumerate(s)])) for s in S}
    by=defaultdict(list)
    for s in S: by[sum(P[s])].append(s)
    for t,I in enumerate(S):
        for J in S[t:]:
            for K in by[sum(P[I])+sum(P[J])]:
                if lr2(P[I],P[J],P[K])==1:
                    horn.append((I,J,K))
                    if I!=J: horn.append((J,I,K))
assert len(horn)==8499
rk=np.array([len(I) for I,J,K in horn],np.int8)
wey=(rk==1)|(rk==7)
P=np.array([[sum((s>>t)&1 for t in range(r,7)) for r in range(8)]
            for s in range(128)],np.int8)
def subarr(q):
    mat=np.zeros((8,len(horn)),np.int8)
    for t,H in enumerate(horn): mat[list(H[q]),t]=1
    return np.ascontiguousarray(P@mat)
I,J,K=map(subarr,range(3))
wt=P.sum(axis=1)
residue=[np.flatnonzero(wt%8==s) for s in range(8)]
reps=[(a,b,7-a-b) for a in range(8) for b in range(a,8) if b<=7-a-b]
fidx=[horn.index(((i,),(j,),(i+j,))) for i,j,h in reps]
seeds=[]; thresholds=[]; defects=[]
for x in range(128):
    for m in range(128):
        vv=residue[(wt[x]+wt[m])%8]
        bot=(wt[x]+wt[m]-wt[vv])//8
        good=bot>=0; vv=vv[good]; bot=bot[good].astype(np.int8)
        sl=(I[x]+J[m])[None,:]-K[vv]-bot[:,None]*rk
        ok=(sl.min(axis=1)>=0)&(sl[:,fidx].min(axis=1)<=1)
        if not np.any(ok): continue
        sl=sl[ok]; vv=vv[ok]; bot=bot[ok]
        wm=sl[:,wey].max(axis=1); nm=sl[:,~wey].max(axis=1)
        tt=np.maximum(np.maximum(1,wm),np.where(nm<=2,1,nm))
        seeds.extend((x,m,int(v),int(b)) for v,b in zip(vv,bot))
        thresholds.extend(tt.tolist()); defects.extend(sl[:,fidx].tolist())
print("binary-gap nonempty seeds meeting at least one selected slab:",len(seeds),
      "margin requirements",sorted(Counter(thresholds).items()),flush=True)

# Exact LR rule, retaining the first four DISTINCT tableaux. If fewer
# than four exist the search exhausts the fiber. Enumerating all tableaux
# of a large seed is unnecessary: four translate at once.
cpp=r'''
#include <cstdio>
#include <algorithm>
using namespace std;
int L[8],M[8],V[8],N[8][8],used[8],sol[4][8][8],cnt;
void decode(int s,int b,int*p){
    p[7]=b;for(int r=6;r>=0;--r)p[r]=p[r+1]+((s>>r)&1);
}
void dfs(int r,int c,int right){
    if(cnt==4)return;
    if(r==8){
        for(int i=0;i<8;i++)for(int j=0;j<8;j++)sol[cnt][i][j]=N[i][j];
        ++cnt;return;
    }
    if(c<=L[r]){
        dfs(r+1,r==7?0:V[r+1],7);return;
    }
    int lo=0;
    if(r && c>L[r-1]){
        int end=L[r-1];
        for(int t=0;t<8;t++)if((end+=N[r-1][t])>=c){lo=t+1;break;}
    }
    for(int t=lo;t<=min(right,r)&&cnt<4;t++){
        if(used[t]>=M[t]||(t&&used[t]>=used[t-1]))continue;
        ++used[t];++N[r][t];dfs(r,c-1,t);--N[r][t];--used[t];
    }
}
int main(){
    int a,b,c,z;
    const int ii[]={0,0,0,0,1,1,1,2},jj[]={0,1,2,3,1,2,3,2};
    while(scanf("%d%d%d%d",&a,&b,&c,&z)==4){
        decode(a,0,L);decode(b,0,M);decode(c,z,V);
        cnt=0;dfs(0,V[0],7);
        putchar(cnt);
        for(int o=0;o<8;o++){
            int i=ii[o],j=jj[o],k=i+j,hist[7]={};
            if(cnt<4 && L[i]+M[j]-V[k]==1)for(int n=0;n<cnt;n++){
                auto &A=sol[n];int d[7],p=0;
                for(int s=1;s<=j;s++){
                    int t=L[i+s-1]-L[i+s];
                    for(int e=0;e<s-1;e++)t+=A[i+s-1][e];
                    for(int e=0;e<s;e++)t-=A[i+s][e];
                    d[p++]=t;
                }
                for(int e=j;e<k;e++){
                    int t=0;for(int r=0;r<k;r++)t+=A[r][e];
                    for(int r=0;r<=k;r++)t-=A[r][e+1];
                    d[p++]=t;
                }
                for(int r=k+1;r<8;r++)d[p++]=A[r][j];
                int s=0;for(int e=0;e<7;e++){
                    if(d[e]<0||d[e]>1)return 2;
                    hist[e]+=d[e];s+=d[e];
                }
                if(s!=1||p!=7)return 3;
            }
            for(int t:hist)putchar(t);
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    src=Path(td)/"fiber.cpp"; exe=Path(td)/"fiber"
    src.write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    data="".join("%d %d %d %d\n"%s for s in seeds).encode()
    out=subprocess.run([str(exe)],input=data,stdout=subprocess.PIPE,check=True).stdout
hives=np.frombuffer(out,np.uint8).reshape(len(seeds),57)
cc=hives[:,0]; assert cc.min()>=1
classes=hives[:,1:].reshape(-1,8,7)
seeds=np.array(seeds,np.int32); th=np.array(thresholds,np.uint8); D=np.array(defects)
key=seeds[:,0]|(seeds[:,1]<<7)|(seeds[:,2]<<14)
print("capped seed multiplicities",np.bincount(cc,minlength=5).tolist(),flush=True)
def cost(s):
    k=v=0
    for i in range(7):
        k=0 if (s>>i)&1 else k+1; v+=k
    return v
cs=np.array(list(map(cost,range(128))),np.int16)
idx=np.arange(1<<21,dtype=np.int32)
x=cs[idx&127];m=cs[(idx>>7)&127];v=cs[idx>>14]
adm=(x+m+v<=13)&(np.maximum(np.maximum(x,m),v)<=9)&(idx!=(42|(42<<7)|(42<<14)))
del x,m,v
def upward(z):
    for k in range(21):
        h=1<<k; a=z.reshape(-1,2*h)
        np.minimum(a[:,h:],a[:,:h],out=a[:,h:])
def projected(ok):
    z=np.full(1<<21,255,np.uint8)
    np.minimum.at(z,key[ok],th[ok]); upward(z); return z
for o,rep in enumerate(reps):
    # base: four hives in one seed; valid also if its Weyl slack is zero.
    base=projected((cc==4)&(D[:,o]<=1))
    # dp[q] = smallest margin guaranteeing q hives by adding class
    # lower bounds for the same target. Within one class use MAX.
    dp=np.full((5,1<<21),255,np.uint8); dp[0]=0
    for e in range(7):
        new=dp.copy()
        for b in range(1,4):
            ok=(D[:,o]==1)&(classes[:,o,e]>=b)
            if not np.any(ok):continue
            u=projected(ok)
            for q in range(1,5):
                np.minimum(new[q],np.maximum(dp[max(0,q-b)],u),out=new[q])
        dp=new
    threshold=np.minimum(base,dp[4])
    hist=Counter(threshold[adm].tolist())
    # No support feasibility assumption: counts concern sufficient
    # certificates, not counts of nonempty parameter cells.
    print(rep,"least sufficient other-facet margin (255=no certificate)",
          sorted(hist.items()),"full-gap support",int(threshold[-1]),flush=True)
```
