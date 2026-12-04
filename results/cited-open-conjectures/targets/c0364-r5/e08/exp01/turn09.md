```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from fractions import Fraction
from hashlib import sha256
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# A size-independent four-hive certificate directly at a generator:
# from an arbitrary integral anchor, find three distinct displacements.
# Only use displacements whose negative rhombus changes are all -1.
# Consequently the certificate depends only on the anchor's zero set.
start=monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vnum={v:i for i,v in enumerate(V)}
inter=[vnum[i,j] for i,j in V if i*j and i+j<8]
assert len(inter)==21
D=[]
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in V:
        corners=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vnum for v in corners):
            row=np.zeros(45,dtype=np.int32)
            row[[vnum[v] for v in corners]]=[-1,1,1,-1]
            D.append(row)
D=np.array(D)
assert D.shape==(84,45)

def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells); used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells): return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            used[z]+=1; w[k]=z; ans+=dfs(k+1,lim-ans); used[z]-=1
            if ans==lim: break
        return ans
    return dfs(0,2)

edges=np.zeros((3,8,45),dtype=np.int32)
for f,side in enumerate([[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,i) for i in range(9)]]):
    for j in range(8):
        edges[f,j,vnum[side[j+1]]]=1; edges[f,j,vnum[side[j]]]=-1
subs=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int32)
edge_sums=subs@edges
horn=[]
for r in range(1,8):
    items=[];by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p); items.append(item); by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr2(a,b,v)==1:
                    horn.append((i,j,k))
                    if i!=j: horn.append((j,i,k))
assert len(set(horn))==len(horn)==8499
clauses=[]
# If two sums of rhombus rows coincide, their positivity flags agree.
pairs=defaultdict(list)
for i,j in combinations(range(84),2):
    pairs[(D[i]+D[j]).tobytes()].append((i+1,j+1))
for group in pairs.values():
    for (a,b),(c,d) in combinations(group,2):
        clauses.extend([[-a,c,d],[-b,c,d],[-c,a,b],[-d,a,b]])
print("local balance clauses",len(clauses),flush=True)
for f in range(3):
    for k in range(7):
        j=6-k if f==2 else k
        g=85+7*f+k
        decomps=pairs[(edges[f,j]-edges[f,j+1]).tobytes()]
        assert decomps
        for a,b in decomps:
            clauses.extend([[-g,a,b],[g,-a],[g,-b]])

# Real LP only proposes a representation of each Horn form. Every
# positivity clause is justified by an exact integer row identity.
# Use the antichain of OR clauses: a subclause implies every superclause.
horn_supports=[]; hcert=sha256(); denominators=Counter()
for i,j,k in sorted(horn):
    row=edge_sums[0,i]+edge_sums[1,j]-edge_sums[2,k]
    res=linprog(np.zeros(84),A_eq=D.T,b_eq=row,bounds=(0,None),method="highs")
    assert res.success
    ids=np.flatnonzero(res.x>1e-8)
    f=[Fraction(float(res.x[z])).limit_denominator(10000) for z in ids]
    den=lcm(*(x.denominator for x in f)); nums=[int(x*den) for x in f]
    assert min(nums)>0 and all(sum(k*int(D[z,h]) for k,z in zip(nums,ids))==den*int(row[h]) for h in range(45))
    denominators[den]+=1
    hcert.update(repr((i,j,k,den,list(zip(map(int,ids),nums)))).encode()+b"\n")
    horn_supports.append(sum(1<<int(z) for z in ids))
essential=[]
for b in sorted(set(horn_supports),key=lambda b:(b.bit_count(),b)):
    if not any((c&b)==c for c in essential):essential.append(b)
def indices(b):
    while b:
        z=b&-b; yield z.bit_length(); b-=z
clauses.extend(list(indices(b)) for b in essential)
print("exact Horn decompositions",dict(denominators),"minimal clauses",len(essential),
      "identity digest",hcert.hexdigest(),"seconds",round(monotonic()-start,1),flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;
struct M{uint64_t a,b;int k,id;};
int main(){
    vector<pair<int,int>> col[21];
    for(int r=0;r<84;r++)for(int j=0;j<21;j++){
        int v;cin>>v;if(v)col[j].push_back({r,v});
    }
    vector<M> ms;
    for(int sign:{1,-1}){
        int vals[84]{},bad=0;uint64_t bits[2]{};
        for(int p=1;p<(1<<21);p++){
            int b=__builtin_ctz(p),g=p^(p>>1),dir=(g>>b&1)?sign:-sign;
            for(auto [r,c]:col[b]){
                int old=vals[r];int n=(vals[r]+=dir*c);bad+=(n<-1)-(old<-1);
                if((n<0)!=(old<0))bits[r/64]^=1ULL<<(r%64);
            }
            if(bad)continue;
            int k=__builtin_popcountll(bits[0])+__builtin_popcountll(bits[1]);
            assert(k>0);
            if(k<=12)ms.push_back({bits[0],bits[1],k,sign*g});
        }
    }
    sort(ms.begin(),ms.end(),[](auto x,auto y){
        return array<long long,2>{x.k,x.id}<array<long long,2>{y.k,y.id};
    });
    vector<M> keep;int hist[13]{};
    for(auto m:ms){
        int n=0;
        for(auto l:keep)if(!(l.a&~m.a)&&!(l.b&~m.b)&&++n==3)break;
        if(n<3){keep.push_back(m);hist[m.k]++;}
    }
    FILE*f=fopen("moves","wb");
    for(auto m:keep){int32_t id=m.id;fwrite(&id,4,1,f);}fclose(f);
    cout<<"binary signed moves with <=12 deficits "<<ms.size()<<" retained "<<keep.size()<<" by deficit count:";
    for(int i=1;i<=12;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];cout<<endl;
}
'''
with TemporaryDirectory(prefix="s9anchor_") as name:
    wd=Path(name); (wd/"moves.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","moves.cpp","-o","run"],cwd=wd,check=True)
    subprocess.run(["./run"],cwd=wd,check=True,timeout=65,input=" ".join(map(str,D[:,inter].ravel())).encode())
    ids=np.fromfile(wd/"moves",dtype=np.int32)
moves=(((abs(ids)[:,None]>>np.arange(21))&1)*np.sign(ids)[:,None]).astype(np.int32)
changes=moves@D[:,inter].T
assert np.min(changes)>=-1 and len(set(map(int,ids)))==len(ids)
for z,row in enumerate(changes):
    clauses.append([-(int(j)+1) for j in np.flatnonzero(row<0)]+[106+z])
aux=CardEnc.atmost(lits=list(range(106,106+len(ids))),bound=2,encoding=EncType.seqcounter)
clauses.extend(aux.clauses)
print("SAT variables",aux.nv,"clauses",len(clauses),"move IDs SHA256",
      sha256(ids.astype("<i4").tobytes()).hexdigest(),flush=True)
def loss(m):
    cuts=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(cuts,cuts[1:]))
L=list(map(loss,range(128))); R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
assert len(reps)==7885
def assumptions(t):
    return [(85+7*f+j)*(1 if m>>j&1 else -1) for f,m in enumerate(t) for j in range(7)]
def mask(t):return t[0]|(t[1]<<7)|(t[2]<<14)
cores=[]; result=Counter(); found=[]; first=None; classified={}
with Solver(name="g4",bootstrap_with=clauses) as so:
    for t in reps:
        if monotonic()-start>248:break
        m=mask(t)
        if any(m&a==a and m&b==0 for a,b in cores):
            result["core_reused"]+=1;classified[t]=1;continue
        so.conf_budget(1800)
        val=so.solve_limited(assumptions=assumptions(t))
        if val is False:
            core=so.get_core() or []
            a=sum(1<<(z-85) for z in core if z>0); b=sum(1<<(-z-85) for z in core if z<0)
            cores.append((a,b));result["unsat"]+=1;classified[t]=1
        elif val is None:
            result["budget"]+=1;classified[t]=0
        else:
            result["sat_relaxation"]+=1;classified[t]=-1
            model=so.get_model(); Z=np.array([model[j]>0 for j in range(84)])
            certmoves=ids[np.all(changes[:,~Z]>=0,axis=1)]
            assert len(certmoves)<=2
            if len(found)<12: found.append((t,int(Z.sum()),certmoves.tolist()))
            if first is None:
                exact=linprog(np.zeros(45),A_eq=D[~Z],b_eq=np.zeros(sum(~Z)),A_ub=-D[Z],b_ub=-np.ones(sum(Z)),
                              bounds=(None,None),method="highs")
                sample=None
                if exact.success:
                    h=np.rint(exact.x*4096).astype(np.int64)
                    if np.all(D[~Z]@h==0) and np.min(D[Z]@h)>0:sample=(edges@h).tolist()
                first=(t,sum(1<<int(j) for j in np.flatnonzero(Z)),sample)
print("orbit outcomes",dict(result),"all-width certified (may include empty supports)",sum(v==1 for v in classified.values()),
      "outcome digest",sha256(repr(sorted(classified.items())).encode()).hexdigest(),
      "SAT examples",found,"first (pattern,positive-rhombus bitmask,realizability witness or None)",first,
      "seconds",round(monotonic()-start,1),flush=True)
```
