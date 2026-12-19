```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess, shutil
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Exact subbranch of the gluing: x has blue degree 5, and its five blue
# neighbours induce precisely one red edge uv. Only u,v have blue edges
# to T=N_R(x). Choose the opposite anchor y in T red to both u and v.
E = list(combinations(range(12), 2))
idx = {e:i+1 for i,e in enumerate(E)}
def path(q):
    a,b,c,d,e,f=q
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
cnf = [[-idx[e] for e in combinations(q,2)] for q in combinations(range(12),3)]
cnf += [[idx[e] for e in path(q)] for q in combinations(range(12),6)]
stars = [[idx[tuple(sorted((x,y)))] for y in range(12) if y!=x] for x in range(12)]
for star in stars:
    cnf.extend([-i for i in q] for q in combinations(star,6))
cnf += CardEnc.atleast(list(range(1,67)),bound=28,top_id=66,encoding=EncType.seqcounter).clauses
cat=[]
with Solver(name="cadical195", bootstrap_with=cnf) as s:
    for star in stars[:5]:
        for q in combinations(star,5):
            assumptions = [i if i in q else -i for i in star]
            while s.solve(assumptions=assumptions):
                model=[z for z in s.get_model() if abs(z)<=66]
                cat.append(sum(1<<(z-1) for z in model if z>0))
                s.add_clause([-z for z in model])
assert len(set(cat))==len(cat)==301

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using U=unsigned;
const U T=4095;
U A[18],R[12],bad[13][4096],gaps[4096];
int ord[18],root;
unsigned long long partitions,pairOrders,tries[5],localMasks;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
bool avoid(int n) {
    U starts=0,right=0;
    for(int f=0;f<n;f++) {
        U b=0;
        for(int i=0;i<f;i++) b|=((A[ord[f]]>>ord[i])&1u)<<i;
        if(!b) continue;
        if(starts & (b^(b&-b))) return false;
        U c=b&right;
        if(c) starts|=b&((1u<<(31-__builtin_clz(c)))-1);
        right|=b;
    }
    return true;
}
bool insertTwins(int n,int first) {
    if(n==18) return true;
    for(int j=first;j<=n;j++) {
        for(int i=n;i>j;i--) ord[i]=ord[i-1];
        ord[j]=n;
        tries[n-14]++;
        if(avoid(n+1) && insertTwins(n+1,j+1)) return true;
        for(int i=j;i<n;i++) ord[i]=ord[i+1];
    }
    return false;
}
bool one() {
    // All four other B vertices (one of them x) are indistinguishable.
    for(int i=12;i<18;i++) A[i]=((1u<<18)-1-T) ^ (1u<<i);
    A[12]^=1u<<13; A[13]^=1u<<12;
    for(int i=0;i<12;i++) A[i]=T^(1u<<i)^R[i];
    for(int g=0;g<=12;g++) {
        fill(bad[g],bad[g]+4096,0u);
        for(U t=0;t<=T;t++) if(pc(t)==5) {
            int v[6],n=0;
            for(int i=0;i<=12;i++) {
                if(i==g) v[n++]=12;
                if(i<12 && (t>>i&1)) v[n++]=i;
            }
            int seq[]={v[0],v[5],v[1],v[4],v[2],v[3]};
            U need=0; bool ok=true;
            for(int i=0;i<5;i++) {
                int a=seq[i],b=seq[i+1];
                if(a==12 || b==12) need|=1u<<min(a,b);
                else if(!(A[a]>>b&1)) {ok=false;break;}
            }
            if(ok) bad[g][need]=1;
        }
        for(int bit=0;bit<12;bit++)
            for(U t=0;t<=T;t++) if(t>>bit&1) bad[g][t]|=bad[g][t^(1u<<bit)];
    }
    for(U t=0;t<=T;t++) {
        gaps[t]=0;
        for(int g=0;g<=12;g++) if(!bad[g][t]) gaps[t]|=1u<<g;
    }
    for(U C=1;C<=T;C++) {
        // With uv the only red edge outside T, red-K4 avoidance is exactly
        // independence of the common red neighbours C of u,v in T.
        // Blue crossings can be deleted until C is maximal independent
        // and each t outside C sees just one blue endpoint.
        bool maximal=true; root=-1;
        for(int i=0;i<12;i++) {
            if(C>>i&1) {
                if(C&R[i]) {maximal=false;break;}
                if(pc(R[i])>=4) root=i;
            } else if(!(C&R[i])) {maximal=false;break;}
        }
        if(!maximal || root<0) continue;
        U cover=T^C;
        for(U u=cover;u;u=(u-1)&cover) {
            U v=cover^u;
            if(!v || u>v || !gaps[u] || !gaps[v]) continue;
            partitions++;
            int c=pc(R[root]);
            assert(c==4 || c==5);
            // The opposite anchor's open red neighbourhood is R[root] plus
            // all six outsiders. Its mask has a blue c-clique, a blue K6-uv,
            // and the crossing colours just assigned to members of R[root].
            localMasks++;
            for(int i=0;i<12;i++) {
                A[i]&=T;
                A[i]|=((u>>i)&1u)<<12 | ((v>>i)&1u)<<13;
            }
            A[12]=(A[12]&~T)|u;
            A[13]=(A[13]&~T)|v;
            for(U gu=gaps[u];gu;gu&=gu-1) for(U gv=gaps[v];gv;gv&=gv-1) {
                int a=lo(gu),b=lo(gv);
                for(int rev=0;rev<=int(a==b);rev++) {
                    int n=0;
                    for(int i=0;i<=12;i++) {
                        if(a==i) ord[n++]=12+rev;
                        if(b==i) ord[n++]=13-rev;
                        if(i<12) ord[n++]=i;
                    }
                    pairOrders++;
                    if(avoid(14) && insertTwins(14,0)) return true;
                }
            }
        }
    }
    return false;
}
int main() {
    int k=0;
    while(cin>>R[0]) {
        for(int i=1;i<12;i++) cin>>R[i];
        k++;
        if(one()) {
            cout<<"FOUND "<<k<<" x,y in final order ";
            for(int a:{14,root}) cout<<find(ord,ord+18,a)-ord<<" ";
            cout<<"\nRED";
            for(int i=0;i<18;i++) {
                U row=0;
                for(int j=i+1;j<18;j++) if(!(A[ord[i]]>>ord[j]&1)) row|=1u<<j;
                cout<<" "<<row;
            }
            cout<<endl;
            return 0;
        }
    }
    cout<<"EXHAUSTED "<<k<<" partitioned covers "<<partitions
        <<" core orders "<<pairOrders<<" ordered twin insertions tried";
    for(int i=0;i<4;i++) cout<<" "<<tries[i];
    cout<<endl;
}
'''
inputs=[]
for m in sorted(cat):
    row=[0]*12
    for bit,(i,j) in enumerate(E):
        if m>>bit&1:
            row[i]|=1<<j
            row[j]|=1<<i
    inputs.append(" ".join(map(str,row)))
with TemporaryDirectory() as td:
    wd=Path(td)
    (wd/"g.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-o",str(wd/"g"),str(wd/"g.cc")],check=True)
    res=subprocess.run([str(wd/"g")],input="\n".join(inputs),text=True,capture_output=True,timeout=270,check=True)
    print(res.stdout,flush=True)
if "RED " in res.stdout:
    rows=list(map(int,res.stdout.split("RED ")[1].split()))
    def red(i,j): return (rows[min(i,j)]>>max(i,j))&1
    r=[all(red(i,j) for i,j in combinations(q,2)) for q in combinations(range(18),4)]
    b=[not any(red(i,j) for i,j in path(q)) for q in combinations(range(18),6)]
    print("red K4",sum(r),"/",len(r),"blue AP6",sum(b),"/",len(b))
    assert not any(r) and not any(b)
    print("lex red mask",hex(sum(red(*e)<<i for i,e in enumerate(combinations(range(18),2)))))
```
