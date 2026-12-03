```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache

import numpy as np

# Make the first symbolic cut depend on the unknown matrix's actual degrees.
# For each possible degree vector D choose a single legal R(D)<=D nearest
# to (48/81)D. An avoider must violate a cut for (R(row h),R(col h)).
# Tabulate the sharp upper envelope of R(D)(I) at every D(I), then count
# *all* matrices in the resulting disjunction by four-block generating
# functions (an upper bound on avoiders, with overlaps not subtracted).
# This makes no assumption on support.
A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
def compositions(n,d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for a in compositions(n-i,d-1):
                yield (i,)+a
def margins():
    out=[]
    for t in range(8):
        v=np.array([(-t)%8,t,t,t,(-2*t)%8])
        for a in compositions((48-int(v.sum()))//8,5):
            out.append(v+8*np.array(a))
    v=np.array(out)
    assert len(v)==595 and np.all(v.sum(1)==48) and not np.any((v@A)%8)
    return v
v=margins()
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
using namespace std;
using P=array<int,5>;
P V[595],D;
int U[32][82],L[32][82],N[32][82],mindeg,maxdeg;
long long choices;
int worst,example[5],selected[5];
void visit(int i,int rem){
    if(i<5){
        int l=max(mindeg,rem-maxdeg*(4-i)),u=min(maxdeg,rem-mindeg*(4-i));
        for(D[i]=l;D[i]<=u;D[i]++)visit(i+1,rem-D[i]);
        return;
    }
    if(rem)abort();
    int best=1000000,tie=2000000000,k=-1;
    for(int p=0;p<595;p++){
        auto &r=V[p];
        if(r[0]>D[0]||r[1]>D[1]||r[2]>D[2]||r[3]>D[3]||r[4]>D[4])continue;
        int s=0,w=0;
        for(int j=0;j<5;j++){
            int e=27*r[j]-16*D[j];
            s+=max(0,e);w+=e*e;
        }
        if(s<best||(s==best&&w<tie)){best=s;tie=w;k=p;}
    }
    if(k<0)abort();
    choices++;
    if(best>worst){worst=best;copy(D.begin(),D.end(),example);copy(V[k].begin(),V[k].end(),selected);}
    int x[32]={},y[32]={};
    for(int m=1;m<32;m++){
        int j=__builtin_ctz(unsigned(m)),p=m&(m-1);
        x[m]=x[p]+D[j];y[m]=y[p]+V[k][j];
        U[m][x[m]]=max(U[m][x[m]],y[m]);
        L[m][x[m]]=min(L[m][x[m]],y[m]);
        N[m][x[m]]++;
    }
}
int main(){
    for(auto &r:V)for(int &x:r)if(!(cin>>x))return 2;
    while(cin>>mindeg>>maxdeg){
        for(int m=0;m<32;m++)for(int x=0;x<=81;x++){U[m][x]=-100;L[m][x]=100;N[m][x]=0;}
        choices=worst=0;visit(0,81);
        printf("DOMAIN %d %d %lld %d",mindeg,maxdeg,choices,worst);
        for(int x:example)printf(" %d",x);
        for(int x:selected)printf(" %d",x);
        puts("");
        for(int m=1;m<31;m++)for(int x=0;x<=81;x++)
            if(N[m][x])printf("%d %d %d %d %d\n",m,x,L[m][x],U[m][x],N[m][x]);
    }
}
'''
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
domains=[(max(5,5*l),5*u) for l,u in itertools.product(range(4),range(4,8))]
domains=list(dict.fromkeys(domains))
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"envelope")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job=subprocess.run([path],input="\n".join(" ".join(map(str,r)) for r in list(v)+domains),
                       capture_output=True,text=True,check=True,timeout=125)
env={}
for line in job.stdout.splitlines():
    p=line.split()
    if p[0]=="DOMAIN":
        lo,hi,num,dev,*raw=map(int,p[1:])
        low=np.full((32,82),100,dtype=int)
        up=np.full((32,82),-100,dtype=int)
        env[lo,hi]=(low,up)
        if (lo,hi)==(5,35):
            print("full domain: legal side degree vectors",num,
                  "maximum minimal positive rounding error numerator / 27",dev,
                  "degree vector",raw[:5],"chosen legal margin",raw[5:],flush=True)
    else:
        m,x,l,u,n=map(int,p)
        low[m,x]=l
        up[m,x]=u

@lru_cache(None)
def ways(area,lo,hi):
    p=[0]*82
    p[0]=1
    for _ in range(area):
        p=[sum(p[max(0,t-hi):t-lo+1]) if t>=lo else 0 for t in range(82)]
    return tuple(p)

# For fixed I,J and blocks (a,b;c,d), a violating cut is possible only
# if a <= U_I(a+b)+U_J(a+c)-49. Each quadruple has exactly the product
# of the four polynomial coefficients. Use transpose symmetry for the count,
# but do not assume that the deterministic tie breaker preserves S3.
@lru_cache(None)
def blockdata(i,j,lo,hi):
    p,q,r,s=i*j,i*(5-j),(5-i)*j,(5-i)*(5-j)
    wp,wq,wr,ws=(ways(n,lo,hi) for n in (p,q,r,s))
    a=[];x=[];y=[];d=[];w=[]
    for aa in range(p*lo,min(81,p*hi)+1):
        for bb in range(q*lo,min(81-aa,q*hi)+1):
            for cc in range(max(r*lo,81-aa-bb-s*hi),min(r*hi,81-aa-bb-s*lo)+1):
                dd=81-aa-bb-cc
                a.append(aa);x.append(aa+bb);y.append(aa+cc);d.append(dd)
                w.append(wp[aa]*wq[bb]*wr[cc]*ws[dd])
    return tuple(np.array(z,dtype=int) for z in (a,x,y,d)),w

signature=[]
for lo in range(4):
    for hi in range(7,3,-1):
        loD,hiD=max(5,5*lo),5*hi
        L,U=env[loD,hiD]
        tot=ways(25,lo,hi)[81]
        missed=0
        maxdiag=-1
        worst=None
        cutcounts={}
        for I in range(1,31):
            i=I.bit_count()
            for J in range(I,31):
                j=J.bit_count()
                (a,x,y,d),weights=blockdata(i,j,lo,hi)
                possible=(a+49<=U[I,x]+U[J,y])
                ids=np.flatnonzero(possible)
                if not len(ids):
                    continue
                mult=1 if I==J else 2
                n=mult*sum(weights[k] for k in ids)
                missed+=n
                k=int(ids[np.argmax((a+d)[ids])])
                if int(a[k]+d[k])>maxdiag:
                    maxdiag=int(a[k]+d[k])
                    worst=(I,J,(int(a[k]),int(x[k]-a[k]),int(y[k]-a[k]),int(d[k])))
                key=tuple(sorted((i,j)))
                cutcounts[key]=cutcounts.get(key,0)+n
        proven=max(0,tot-missed)
        print("cell interval",(lo,hi),"total matrices",tot,
              "sum of upper bounds across blocking cuts",missed,
              "certified matrices >=",proven,
              "max two diagonal blocks in a potential first cut",maxdiag,flush=True)
        if (lo,hi)==(0,7):
            print("full-domain cut contributions by unordered subset sizes",sorted(cutcounts.items()))
            print("largest diagonal example (row mask, column mask, a,b,c,d)",worst,flush=True)
        signature.append((lo,hi,tot,missed))
        blockdata.cache_clear()

# A sharper simultaneous global bound: stratify by the exact cell minimum
# and maximum. Inside a quadruple count matrices with this minimum AND
# maximum by inclusion-exclusion. The policy still uses the bounding interval.
def stratum_ways(areas,vals,l,u):
    masks=((l,u,1),(l+1,u,-1),(l,u-1,-1),(l+1,u-1,1))
    return sum(sign*math.prod(ways(n,ll,uu)[t] for n,t in zip(areas,vals))
               for ll,uu,sign in masks if ll<=uu)

globmiss=0
for lo,hi,tot,missed in signature:
    actual=stratum_ways((25,),(81,),lo,hi)
    if not missed or not actual:
        continue
    L,U=env[max(5,5*lo),5*hi]
    s=0
    for i in range(1,5):
        for j in range(i,5):
            (a,x,y,d),w=blockdata(i,j,lo,hi)
            ncut=np.zeros(len(a),dtype=int)
            for I in range(1,31):
                if I.bit_count()!=i:continue
                for J in range(1,31):
                    if J.bit_count()!=j or (i==j and J<I):continue
                    ncut+=(1 if I==J else 2)*(a+49<=U[I,x]+U[J,y])
            areas=(i*j,i*(5-j),(5-i)*j,(5-i)*(5-j))
            for k in np.flatnonzero(ncut):
                vals=(int(a[k]),int(x[k]-a[k]),int(y[k]-a[k]),int(d[k]))
                s+=int(ncut[k])*stratum_ways(areas,vals,lo,hi)
    globmiss+=min(s,actual)
    blockdata.cache_clear()
assert sum(stratum_ways((25,),(81,),l,u) for l,u,_,_ in signature)==ways(25,0,7)[81]
print("unrestricted total",ways(25,0,7)[81],"rigorous upper bound on number of avoiding h",
      globmiss,"rigorous lower bound on number with N48>0",ways(25,0,7)[81]-globmiss)
```
