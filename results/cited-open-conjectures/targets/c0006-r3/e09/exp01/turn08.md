```python
from collections import Counter
from itertools import combinations, permutations
from multiprocessing import get_context
from time import monotonic
import os, shutil, subprocess, tempfile
import numpy as np
from scipy.sparse import csr_matrix
from pysat.solvers import Solver
from pysat.formula import IDPool

# Project each wedge L-H-R onto its two saturated cliques. The state on
# an oriented clique XY is the binary shuffle (0=X, 1=Y). A transition
# u -> v is allowed if SOME interleaving of its two satellite streams has
# exact maximum 2t. Every avoiding five-type word gives a closed five-walk.
# Check successively whether type-order compatibility kills those walks.
source = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int t,n,cap,cnt[3],w[24],id[1<<16],num;
vector<unsigned char> rel;
long long words,avoid;
void visit(int i,int u,int v){
 if(i<n){
  for(int c=0;c<3;c++)if(cnt[c]<t){
   // First satellite is L, using the L<->R symmetry.
   if(c==2&&!cnt[0])continue;
   cnt[c]++;w[i]=c;
   visit(i+1,c==2?u:2*u+(c==1),c==0?v:2*v+(c==2));
   cnt[c]--;
  }
  return;
 }
 words+=2;
 // Row DP from the inside; all edges except L-R are blue.
 int R[24];fill(R,R+n,1);
 for(int a=n-1;a>=0;a--){
   int l=1;
   for(int b=a+1;b<n;b++)if(abs(w[a]-w[b])!=2){
     int x=R[b];R[b]=max(x,1+l);l=max(l,1+x);
   }
   if(l>cap)return;
 }
 avoid+=2;
 int mask=(1<<(2*t))-1;
 rel[id[u]*num+id[v]]=1;
 rel[id[mask^v]*num+id[mask^u]]=1;
}
int main(int argc,char**argv){
 t=atoi(argv[1]);n=3*t;cap=2*t;
 for(int u=0;u<(1<<(2*t));u++)if(__builtin_popcount((unsigned)u)==t)id[u]=num++;
 rel.resize(num*num);
 visit(0,0,0);
 FILE*f=fopen(argv[2],"wb");fwrite(rel.data(),1,rel.size(),f);fclose(f);
 printf("t=%d triple words %lld, avoiding %lld, pair-shuffle transitions %d\n",
        t,words,avoid,(int)count(rel.begin(),rel.end(),1));fflush(stdout);
}
"""

def study(arg):
    exe,td,t=arg
    path=os.path.join(td,str(t)+".bin")
    subprocess.run([exe,str(t),path],check=True)
    words=[format(u,"0%db"%(2*t)) for u in range(1<<(2*t)) if u.bit_count()==t]
    m=len(words)
    a=np.fromfile(path,dtype=np.uint8).reshape((m,m))
    def cycles(dom):
        ids=[np.flatnonzero(d) for d in dom]
        mats=[csr_matrix(a[np.ix_(ids[k],ids[(k+1)%5])],dtype=np.int64)
              for k in range(5)]
        r=mats[0]
        for x in mats[1:]:
            r=r@x
        return int(r.diagonal().sum())
    types="ABEDC"   # clockwise around the BLUE type cycle
    first=[w[0]=="1" for w in words]
    last=[w[-1]=="1" for w in words]
    first=np.array(first);last=np.array(last)
    cases=[]
    for p in ("ABDCE","ABDEC"):
        for q in ("DCEAB","DCEBA","DEABC","DEACB","DEBAC","DEBCA","DECAB","DECBA"):
            dom=[]
            for x,y in zip(types,types[1:]+types[:1]):
                dom.append((first==(p.index(y)<p.index(x))) &
                           (last==(q.index(y)<q.index(x))))
            val=cycles(dom)
            if val:
                cases.append((p,q,val,dom))
    allwalks=cycles([np.ones(m,dtype=bool)]*5)
    print("walks",t,"unrestricted",allwalks,"with admissible extreme orders",
          [(p,q,v) for p,q,v,_ in cases],flush=True)

    # Given five binary projections, test whether their individual event
    # comparisons can be part of a single total order. Acyclicity for a
    # chosen profile is checked exactly, learning a nogood on just the
    # edge comparisons of a directed cycle rather than all five shuffles.
    # This still relaxes the relative ordering of the two satellite streams.
    if not cases:
        return
    from pysat.card import CardEnc,EncType
    n=5*t
    positions=[([i for i,c in enumerate(w) if c=="0"],
                [i for i,c in enumerate(w) if c=="1"]) for w in words]
    outcomes=[]
    for p,q,val,dom in cases:
        pool=IDPool()
        ids=[list(map(int,np.flatnonzero(d))) for d in dom]
        X=[{u:pool.id() for u in D} for D in ids]
        cnf=[]
        for k in range(5):
            k1=(k+1)%5
            vs=list(X[k].values())
            cnf.append(vs)
            cnf.extend(CardEnc.atmost(vs,bound=1,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
            for u in ids[k]:
                cnf.append([-X[k][u]]+[X[k1][v] for v in ids[k1] if a[u,v]])
        # Bits for individual comparisons propagated by the chosen shuffle.
        # Add a common order of all 5t occurrences, via transitivity only:
        # x<y and y<z imply x<z, and likewise after reversing all three.
        order={(i,j):pool.id() for i,j in combinations(range(n),2)}
        def lt(i,j):
            return order[i,j] if i<j else -order[j,i]
        for i,j,k in combinations(range(n),3):
            x,y,z=lt(i,j),lt(j,k),lt(i,k)
            cnf.extend(([-x,-y,z],[x,y,-z]))
        for k in range(5):
            k1=(k+1)%5
            for r in range(t-1):
                cnf.append([lt(k*t+r,k*t+r+1)])
            for u,lit in X[k].items():
                z,o=positions[u]
                # Adjacent comparisons in the merge imply all cross orders.
                seq=[None]*(2*t)
                for r in range(t):
                    seq[z[r]]=k*t+r
                    seq[o[r]]=k1*t+r
                for i,j in zip(seq,seq[1:]):
                    if i//t!=j//t:
                        cnf.append([-lit,lt(i,j)])
        for x,y in zip(p,p[1:]):
            cnf.append([lt(types.index(x)*t,types.index(y)*t)])
        for x,y in zip(q,q[1:]):
            cnf.append([lt(types.index(y)*t+t-1,types.index(x)*t+t-1)])
        with Solver(name="cadical195",bootstrap_with=cnf) as s:
            if not s.solve():
                outcomes.append((p,q,"no consistent clique projections"))
                continue
            model=set(s.get_model())
            seq=sorted(range(n),key=lambda j:sum(lt(i,j) in model for i in range(n) if i!=j))
            w="".join(types[i//t] for i in seq)
            def score(v):
                R=[1]*len(v);mx=1
                for i in reversed(range(len(v))):
                    l=1
                    for j in range(i+1,len(v)):
                        if (types.index(v[i])-types.index(v[j]))%5 in (0,1,4):
                            l,R[j]=max(l,R[j]+1),max(R[j],l+1)
                    mx=max(mx,l)
                return mx
            full=score(w)
            wedge=[score("".join(c for c in w if (types.index(c)-k)%5 in (0,1,4)))
                   for k in range(5)]
            assert all(w.count(c)==t for c in types)
            outcomes.append((p,q,"consistent",w,full,wedge))
    print("common chronological order",t,"UNSAT",
          sum(len(x)==3 for x in outcomes),"of",len(outcomes),
          "sample surviving relaxations",
          [x for x in outcomes if len(x)>3][:3],flush=True)
    for x in outcomes:
        if len(x)>3 and x[4]==2*t:
            print("VERIFIED COUNTEREXAMPLE",t,x[3],x[4],flush=True)

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as td:
        exe=os.path.join(td,"triple")
        subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                        "-x","c++","-","-o",exe],input=source,text=True,check=True)
        with get_context("fork").Pool(2) as pool:
            for _ in pool.imap_unordered(study,[(exe,td,t) for t in (1,2,3,4,5,6)]):
                pass
```
