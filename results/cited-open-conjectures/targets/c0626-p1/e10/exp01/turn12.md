```python
import itertools as it
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
import numpy as np

# Close the dimension-six profiles with a fiber of eight. Recover EVERY
# normalized marked eight, then quotient by the linear parts of the core
# automorphisms. A nonzero fiber has a free shear; for the zero fiber its
# horizontal offset must instead be enumerated.
src = r'''
#include <cstdint>
#include <cstdio>
constexpr int Q=729,L=12;
struct Bits{uint64_t w[L]{};};
int ad[Q][Q],ng[Q],X[8]; Bits pairOK[Q],triOK[Q];
inline void put(Bits& b,int x){b.w[x/64]|=1ULL<<(x%64);}
inline bool has(const Bits& b,int x){return (b.w[x/64]>>(x%64))&1;}
inline int pop(Bits& b){
 for(int i=0;i<L;i++)if(b.w[i]){int k=__builtin_ctzll(b.w[i]);b.w[i]&=b.w[i]-1;return 64*i+k;}
 return -1;
}
inline void meet(Bits& b,const Bits& c){for(int i=0;i<L;i++)b.w[i]&=c.w[i];}
void go(Bits A,int n,int s){
 int x;
 while((x=pop(A))>=0){
  if(n==6){
   int y=ng[ad[s][x]];
   if(y<=x||!has(A,y)||!has(pairOK[x],y))continue;
   bool ok=true;for(int j=0;j<n;j++)if(!has(triOK[ad[x][X[j]]],y))ok=false;
   if(ok){for(int j=0;j<6;j++)printf("%d ",X[j]);printf("%d %d\n",x,y);}
  }else{
   Bits B=A;meet(B,pairOK[x]);for(int j=0;j<n;j++)meet(B,triOK[ad[x][X[j]]]);
   int t=0;for(auto u:B.w)t+=__builtin_popcountll(u);
   if(t>=7-n){X[n]=x;go(B,n+1,ad[s][x]);}
  }
 }
}
int main(){
 for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){int a=x,b=y,s=0;
  for(int p=1;p<Q;p*=3){s+=(a%3+b%3)%3*p;a/=3;b/=3;}ad[x][y]=s;}
 for(int x=0;x<Q;x++)ng[x]=ad[x][x];
 int H[Q],J[Q],root[Q];
 for(auto& x:H)if(scanf("%d",&x)!=1)return 2;
 for(auto& x:J)if(scanf("%d",&x)!=1)return 2;
 for(auto& x:root)if(scanf("%d",&x)!=1)return 2;
 Bits A;for(int x=0;x<Q;x++){put(A,x);for(int y=0;y<Q;y++){
  int s=ad[x][y];if(H[s])put(pairOK[x],y);if(s&&J[ng[s]])put(triOK[x],y);}}
 int x;while((x=pop(A))>=0)if(root[x]){Bits B=A;meet(B,pairOK[x]);X[0]=x;go(B,1,x);}
}
'''
p=3**np.arange(6)
V=(np.arange(729)[:,None]//p%3).astype(np.int16)
add=(((V[:,None,:]+V[None,:,:])%3)@p).astype(np.int16)
neg=add.diagonal().copy()
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
per=np.array(list(it.permutations(range(8))),dtype=np.int16)
profiles=[(a,b,14-a-b) for a in range(15) for b in range(15-a)
          if b<=14-a-b and (b-(14-a-b))%3==0 and max(a,b,14-a-b)==8]

with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"fiber.cpp"; exe=Path(td)/"fiber"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(path),"-o",str(exe)],check=True)
    for extra in (0,13,368):
        u=list(map(int,p))+[0,extra]; U=V[u]
        sums=((occ@U)%3)@p
        C=np.bincount(occ.sum(1)*729+sums,minlength=17*729).reshape(17,729)>0
        A=(U[per[:,:6]]-U[per[:,6],None,:])%3
        good=np.all(((V[extra]@A+U[per[:,6]])%3)==U[per[:,7]],axis=1)
        A=np.unique(A[good],axis=0)
        sym=np.array([((V@a)%3)@p for a in A],dtype=np.int16)
        root=np.arange(729)==sym.min(0)
        inp=np.r_[~C[9],~C[12],root].astype(int)
        data=subprocess.check_output([str(exe)],input=" ".join(map(str,inp)),text=True)
        marks=[tuple(map(int,line.split())) for line in data.splitlines()]
        orbits=set()
        for X in marks:
            if X not in orbits:
                orbits.add(min(map(tuple,np.sort(sym[:,list(X)],axis=1).tolist())))
        print("extra",extra,"marked eights",len(marks),"full orbits",len(orbits),flush=True)
        totalcore=int(((2*U.sum(0))%3)@p)
        stats=Counter(); surviving=[]
        for X in sorted(orbits):
            # For a fixed offset h in height f, every l-subset horizontal
            # sum is an l-subset sum of X plus l*h. B[j,l,t] says the
            # core and l of X can sum to -t with length 15-j.
            B=np.zeros((7,9,729),dtype=bool)
            for l in range(9):
                I=np.array(list(it.combinations(X,l)),dtype=int).reshape(-1,l) if l else np.empty((1,0),int)
                z=np.unique(((V[I].sum(1))%3)@p)
                for j in range(7):
                    B[j,l]=np.any(C[15-j-l,neg[add[z]]],axis=0)
            for m in profiles:
                f=m.index(8)
                rem=list(m);rem[f]-=8
                tests=[]
                for z in it.product(*(range(v+1) for v in rem)):
                    j=sum(z); ht=(z[1]+2*z[2])%3
                    lb=max([1]+[max(a+1,b-a+1) for a,b in zip(z,rem) if 0<a<b])
                    tests.append((j,ht,lb,z))
                offsets=range(729) if f==0 else [0]
                for h in offsets:
                    stats[m,"placements"]+=1
                    Xh=add[h,list(X)]
                    if f==0:
                        support=set(u)|set(map(int,Xh))
                        if any(int(neg[add[a,b]]) in support for a,b in it.combinations(support,2)):continue
                        if sum((2*u.count(x)+int(x in Xh))//3 for x in support)>=2:continue
                    stats[m,"cap/block"]+=1
                    shifts=(0,h,int(neg[h]))
                    def allowed(j,ht):
                        A=np.ones(729,dtype=bool)
                        for l in range(9):
                            if (l*f+ht)%3==0:
                                A &= ~B[j,l,add[shifts[l%3]]]
                        return A
                    if not allowed(0,0)[0]:continue
                    stats[m,"R avoids"]+=1
                    ty=int(neg[add[totalcore,shifts[8%3]]])
                    cache={(j,g):allowed(j,g) for j,g,lb,z in tests}
                    # Complement inside the six remaining terms. This is
                    # redundant for exact layers of R, and is checked.
                    for (j,g),a in cache.items():
                        g2=(-8*f-g)%3
                        assert np.array_equal(a,cache[6-j,g2][add[ty,neg]])
                    if any(cache[j,g].sum()<lb for j,g,lb,z in tests):continue
                    if not cache[6,(-8*f)%3][ty]:continue
                    stats[m,"layer cardinality"]+=1
                    # For a possible remaining point of height g, all
                    # subprofiles containing it have enough alternatives
                    # after deleting that point. In particular every other
                    # required fiber must have enough compatible neighbors.
                    can=[]
                    for g,n in enumerate(rem):
                        a=cache[1,g].copy() if n else np.zeros(729,dtype=bool)
                        if g==0:
                            for x,y in it.combinations(set(u),2):a[neg[add[x,y]]]=False
                            if extra==0:a[list(set(u)-{0})]=False
                        if g==f:a[Xh]=False
                        if (2*f+g)%3==0:
                            for x,y in it.combinations(Xh,2):a[neg[add[x,y]]]=False
                        if (f+g)%3==0 and f!=0:
                            for x,y in it.product(u,Xh):a[neg[add[x,y]]]=False
                        can.append(a)
                    changed=True
                    while changed and all(a.sum()>=n for a,n in zip(can,rem)):
                        changed=False
                        for g,n in enumerate(rem):
                            ii=np.flatnonzero(can[g])
                            for t,k in enumerate(rem):
                                need=k-int(t==g)
                                if need<=0:continue
                                jj=np.flatnonzero(can[t])
                                adj=cache[2,(g+t)%3][add[ii[:,None],jj]]
                                if t==g:adj &= ii[:,None]!=jj
                                bad=ii[adj.sum(1)<need]
                                if len(bad):can[g][bad]=False;changed=True
                    if any(a.sum()<n for a,n in zip(can,rem)):continue
                    stats[m,"pair degree"]+=1
                    surviving.append((m,X,h,[int(a.sum()) for a in can]))
        for m in profiles:
            print("profile",m,"counts (placements,cap/block,R avoids,layer bounds,pair degrees)",
                  [stats[m,k] for k in ("placements","cap/block","R avoids","layer cardinality","pair degree")])
        print("surviving samples",surviving[:6],flush=True)
```
