```python
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Resolve the 84 outstanding orientations from turn 13. The search
# changes already assigned columns: a failed greedy extension does
# not imply the simultaneous-basis equations are inconsistent.
survivors = {
    24: [16510898,798923,15978292,15658730,1118487,15658728,1118517,15658698,
         1118611,15658604,1119001,15658214,1331533,15445682,1331541,15445674,
         2396747,14380468,2396751,14380464,2396765,14380450,2396879,14380336,
         2397773,14379442,2397789,14379426,2397931,2404971,14372244,2405967,2405997],
    25: [32472028,3247207,30307224,3247211,30307220],
    27: [3939919,130277808,19173963,115043764,19173967,115043760,19173983,115043744,
         19173999,115043728,19174095,115043632,19174127,115043600,19174239,115043488,
         19174255,115043472,19174987,115042740,19174991,115042736,19175003,115042724,
         19175007,115042720,19175023,115042704,19175035,115042692,19175115,115042612,
         19175147,115042580,19175275,115042452,19175371,115042356,19176031,115041696,
         19177039,115040688,19699291,114518436,19699403,114518324],
}
cases = {}
for n, L in survivors.items():
    for C in L:
        B = C ^ ((1<<n)-1)
        W = min((B,C),key=lambda x:(x.bit_count(),x))
        cases.setdefault((n,W),[]).append(C)
assert sum(map(len,cases.values())) == 84

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=unsigned;
int parity(U x){return __builtin_parity(x);}
int low(U x){return __builtin_ctz(x);}
int rankW(const vector<int>& w,const vector<U>& col,int skip=-1){
    U piv[32]={};int rank=0;
    for(int j:w) if(j!=skip){
        U u=col[j];
        while(u){
            int k=low(u);
            if(piv[k]) u^=piv[k];else{piv[k]=u;++rank;break;}
        }
    }
    return rank;
}
struct Space{int k;U v[32];};
Space orth(const vector<int>& w,const vector<U>& col,int skip,int d){
    Space H{};H.k=d;
    for(int j=0;j<d;++j)H.v[j]=1u<<j;
    for(int i:w) if(i!=skip){
        int j=0;
        while(j<H.k && !parity(col[i]&H.v[j]))++j;
        if(j==H.k)continue;
        U h=H.v[j];H.v[j]=H.v[--H.k];
        for(j=0;j<H.k;++j)if(parity(col[i]&H.v[j]))H.v[j]^=h;
    }
    assert(H.k>0);
    return H;
}
int main(){
    int n;U W;
    while(scanf("%d %u",&n,&W)==2){
        int d=__builtin_popcount(W);U size=1u<<d,mask=size-1;
        vector<vector<int>> win(n),inc(n);
        for(int t=0;t<n;++t)for(U p=W;p;p&=p-1){
            int i=(low(p)+t)%n;win[t].push_back(i);inc[i].push_back(t);
        }
        mt19937 gen(W^(unsigned(n)*2654435761u));
        auto start=chrono::steady_clock::now();
        bool solved=false;int steps=0,mindef=n*d;
        while(!solved && chrono::steady_clock::now()-start<chrono::milliseconds(2400)){
            vector<U> col(n);
            for(U &x:col)x=1+gen()%mask;
            for(int step=0;step<350 && !solved;++step,++steps){
                vector<int> bad;int deficit=0;
                for(int t=0;t<n;++t){
                    int loss=d-rankW(win[t],col);
                    if(loss)bad.push_back(t);
                    deficit+=loss;
                }
                mindef=min(mindef,deficit);
                if(!deficit){
                    printf("CODE %d %u %d",n,W,steps);
                    for(U x:col)printf(" %u",x);
                    puts("");fflush(stdout);solved=true;break;
                }
                int t=bad[gen()%bad.size()],i;
                if(gen()%9){
                    int rk=rankW(win[t],col);
                    vector<int> movable;
                    for(int j:win[t])if(rankW(win[t],col,j)==rk)movable.push_back(j);
                    assert(!movable.empty());i=movable[gen()%movable.size()];
                }else i=gen()%n;
                vector<Space> H;
                for(int t:inc[i])H.push_back(orth(win[t],col,i,d));
                auto score=[&](U x){
                    int z=0;
                    for(auto &h:H)for(int j=0;j<h.k;++j)if(parity(h.v[j]&x)){++z;break;}
                    return z;
                };
                // A new column avoids a span iff at least one of its
                // orthogonal checks evaluates to 1. Randomly choose
                // one nonzero check per span and solve those equations.
                U best=col[i];int val=score(best);
                vector<int> order(d);iota(order.begin(),order.end(),0);
                for(int a=0;a<15;++a){
                    shuffle(order.begin(),order.end(),gen);
                    U piv[32]={};
                    for(int j:order){
                        auto &h=H[j];U u=size;
                        U draw=1+gen()%((1u<<h.k)-1);
                        while(draw){u^=h.v[low(draw)];draw&=draw-1;}
                        while(u&mask){
                            int k=low(u&mask);
                            if(piv[k])u^=piv[k];else{piv[k]=u;break;}
                        }
                    }
                    U x=size|(gen()&mask);
                    for(int k=d-1;k>=0;--k)if(parity(piv[k]&x))x^=1u<<k;
                    x&=mask;int z=score(x);
                    if(z>val || (z==val && gen()%3==0)){best=x;val=z;}
                    if(val==d && best!=col[i])break;
                }
                col[i]=(gen()%45)?best:1+gen()%mask;
            }
        }
        if(!solved){printf("OPEN %d %u %d %d\n",n,W,steps,mindef);fflush(stdout);}
    }
}
'''

def independent_rank(xs):
    piv = {}
    for u in xs:
        while u and u.bit_length() in piv:
            u ^= piv[u.bit_length()]
        if u:
            piv[u.bit_length()] = u
    return len(piv)

with TemporaryDirectory() as td:
    path, exe = Path(td)/"repair.cpp", Path(td)/"repair"
    path.write_text(src,encoding="ascii")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path),"-o",str(exe)],
                   check=True,timeout=35)
    result = subprocess.run([str(exe)],input="".join(f"{n} {W}\n" for n,W in cases),
                            text=True,capture_output=True,check=True,timeout=190)

seen, closed, missing = set(), Counter(), []
times = []
for row in result.stdout.splitlines():
    tag, *nums = row.split()
    n,W,steps,*rest = map(int,nums)
    assert (n,W) in cases and (n,W) not in seen
    seen.add((n,W))
    if tag=="OPEN":
        missing.extend((n,C) for C in cases[n,W])
        print("rank repair unresolved",n,W,"minimum total deficiency",rest[0],flush=True)
        continue
    pts = [i for i in range(n) if W>>i&1]
    d = len(pts)
    assert tag=="CODE" and len(rest)==n and all(0<=x<1<<d for x in rest)
    assert all(independent_rank(rest[(t+i)%n] for i in pts)==d for t in range(n))
    times.append((steps,n,W,rest))
    closed[n] += len(cases[n,W])
assert seen==set(cases)
print("new_verified_codes",len(times),"orientations_closed_by_order",sorted(closed.items()),
      "hardest_code_(steps,n,W,columns)",max(times,default=None),
      "remaining_(n,Cmask)",missing,flush=True)

# Exact general overlap screen for c=8, to identify where further mask
# searches would even be necessary. For L<=4, at a window the total
# k-hole incidences in other windows is at most c(c-1)*choose(4,k)/4,
# since sum_{t!=0} |C intersect (C+t)|=c(c-1).
from math import comb
c,L=8,4
bounds=[]
for r in range(2,L+1):
    a=sum(min(comb(c,k),c*(c-1)*comb(L,k)//(L*(r-1))) for k in range(1,L+1))
    bounds.append((r,1+r*a))
# If every mask has >L shifts, no 2-hole is eligible. Pairwise
# compatible singleton holes are confined to one translate of C-C
# relative to one selected point, so at most 2+c(c-1) holes occur.
assert all(u<=256 for _,u in bounds) and 2+c*(c-1)<=256
print("c8,L<=4: upper_bounds_by_minimum_witness_count",bounds,
      "r>4_upper",2+c*(c-1),"unrestricted_alpha=256 optimum_surplus=0",flush=True)
```
