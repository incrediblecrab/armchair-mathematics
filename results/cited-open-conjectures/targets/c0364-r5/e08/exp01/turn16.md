```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Shared SAT relaxation for ALL support orbits. A move cut remains valid
# when the gap pattern changes: it mentions rhombus thresholds, not gaps.
start=monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:i for i,p in enumerate(V)}
inter=[vi[i,j] for i,j in V if i*j and i+j<8]
D=[]
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in V:
        z=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(p in vi for p in z):
            r=np.zeros(45,np.int32);r[[vi[p] for p in z]]=[-1,1,1,-1];D.append(r)
D=np.array(D)
E=np.zeros((3,8,45),dtype=np.int32)
for f,side in enumerate([[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,i) for i in range(9)]]):
    for j in range(8):
        E[f,j,vi[side[j+1]]]=1;E[f,j,vi[side[j]]]=-1
pairs=defaultdict(list)
for i,j in combinations(range(84),2):pairs[(D[i]+D[j]).tobytes()].append((i,j))
balances=[(a,b,c,d) for g in pairs.values() for (a,b),(c,d) in combinations(g,2)]
gaps=[pairs[(E[f,k]-E[f,k+1]).tobytes()] for f in range(3)
      for j in range(7) for k in [6-j if f==2 else j]]
def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)):return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells];right=[idx.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells);used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells):return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]):continue
            used[z]+=1;w[k]=z;ans+=dfs(k+1,lim-ans);used[z]-=1
            if ans==lim:break
        return ans
    return dfs(0,2)
subs=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int32)
ES=subs@E
horn=[]
for r in range(1,8):
    items=[];by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p);items.append(item);by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr2(a,b,v)==1:
                    horn.append((i,j,k))
                    if i!=j:horn.append((j,i,k))
assert len(set(horn))==len(horn)==8499
K=4
def lit(i,k):return 84*(k-1)+i+1
base=[]
for i in range(84):
    base.extend([[-lit(i,k),lit(i,k-1)] for k in range(2,K+1)])
for a,b,c,d in balances:
    for a,b,c,d in ((a,b,c,d),(c,d,a,b)):
        for i in range(K+1):
            for j in range(K+1):
                for k in range(max(1,i+j+1-K),min(i+j,K)+1):
                    base.append(([-lit(a,i)] if i else [])+([-lit(b,j)] if j else [])+
                                [lit(c,k),lit(d,i+j+1-k)])
for i,g in enumerate(gaps):
    u=337+i
    for a,b in g:base.extend([[-u,lit(a,1),lit(b,1)],[u,-lit(a,1)],[u,-lit(b,1)]])
for i,j,k in sorted(horn):
    row=ES[0,i]+ES[1,j]-ES[2,k]
    z=linprog(np.zeros(84),A_eq=D.T,b_eq=row,bounds=(0,None),method="highs")
    assert z.success
    v=np.rint(z.x).astype(np.int32)
    assert v.min()>=0 and np.array_equal(v@D,row)
    base.append([int(x)+1 for x in np.flatnonzero(v)])

# Seed universal cuts with short-deficit moves of BOTH signs, including
# rhombus changes of -2.  For downward moves keep one implication-minimal
# witness; for upward moves keep three.  Dropping moves only weakens SAT.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct M{array<uint64_t,4>x;int g,c;};
int main(){
    vector<pair<int,int>> col[21];
    for(int r=0;r<84;r++)for(int j=0;j<21;j++){int x;cin>>x;if(x)col[j].push_back({r,x});}
    ofstream out("keep",ios::binary);
    for(int sign:{-1,1}){
        vector<M> ms,keep;array<uint64_t,4>x{};int q[84]{},cost=0;
        for(int p=1;p<(1<<21);p++){
            int b=__builtin_ctz(p),g=p^(p>>1),dir=(g>>b&1)?sign:-sign;
            for(auto [r,c]:col[b]){
                int a=q[r],v=q[r]+=dir*c;cost+=max(0,-v)-max(0,-a);
                for(int l=1;l<=2;l++)if((a<=-l)!=(v<=-l))x[(l-1)*2+r/64]^=1ULL<<(r%64);
            }
            if(cost<=9)ms.push_back({x,g,cost});
        }
        sort(ms.begin(),ms.end(),[](auto &a,auto &b){return make_pair(a.c,a.g)<make_pair(b.c,b.g);});
        for(auto m:ms){
            int n=0;
            for(auto& k:keep){
                bool sub=true;for(int a=0;a<4;a++)if(k.x[a]&~m.x[a]){sub=false;break;}
                if(sub&&++n==(sign<0?1:3))break;
            }
            if(n<(sign<0?1:3)){keep.push_back(m);int32_t id=sign*m.g;out.write((char*)&id,4);}
        }
        cout<<"sign "<<sign<<" short moves "<<ms.size()<<" retained "<<keep.size()<<endl;
    }
}
'''
with TemporaryDirectory(prefix="s9univ_") as name:
    wd=Path(name);(wd/"m.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","m.cpp","-o","run"],cwd=wd,check=True)
    subprocess.run(["./run"],cwd=wd,check=True,timeout=30,input=" ".join(map(str,D[:,inter].ravel())).encode())
    moveids=np.fromfile(wd/"keep",dtype=np.int32)
X=(((abs(moveids)[:,None]>>np.arange(21))&1)*np.sign(moveids)[:,None]).astype(np.int32)
Q=X@D[:,inter].T
assert np.min(Q)>=-2
# For each positive move add one new stage of an incremental at-most-two counter.
nv=357
prev=None
def move_clauses(p,q):
    global nv,prev
    c=[-lit(int(i),-int(q[i])) for i in np.flatnonzero(q<0)]
    if p[np.flatnonzero(p)[0]]<0:return [c]
    v,a,b=nv+1,nv+2,nv+3;nv+=3
    cs=[c+[v],[-v,a]]
    if prev is not None:
        x,y=prev
        cs.extend([[-x,a],[-y,b],[-v,-x,b],[-v,-y]])
    prev=a,b
    return cs
for p,q in zip(X,Q):base.extend(move_clauses(p,q))
def loss(m):
    q=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(q,q[1:]))
L=list(map(loss,range(128)));R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
masks=np.array([a|(b<<7)|(c<<14) for a,b,c in reps],dtype=np.int32)
def assumptions(m):return [(337+i)*(1 if m>>i&1 else -1) for i in range(21)]
print("initial global CNF",nv,len(base),"elapsed",round(monotonic()-start,1),flush=True)

# For an uncovered model, enumerate the forced-flat kernel exactly. Add a
# small batch of additional cheap move certificates, shared across orbits.
import sympy as sp
from math import lcm
@lru_cache(maxsize=3)
def family(m):
    z=set()
    for i,g in enumerate(gaps):
        if not (m>>i)&1:
            for a,b in g:z.update((a,b))
    while True:
        n=len(z)
        for a,b,c,d in balances:
            if a in z and b in z:z.update((c,d))
            if c in z and d in z:z.update((a,b))
        if n==len(z):break
    B=sp.Matrix(D[sorted(z)][:,inter]).nullspace()
    n=len(B)
    if n>10:return None
    den=lcm(*(int(x.q) for v in B for x in v))
    B=np.array([[int(den*x) for x in v] for v in B],dtype=np.int16)
    A=((np.arange(3**n)[:,None]//np.array([3**i for i in range(n)]))%3-1).astype(np.int16)@B
    A=A[np.any(A!=0,axis=1)&np.all(A%den==0,axis=1)]//den
    Q=A@D[:,inter].astype(np.int16).T
    ok=np.min(Q,axis=1)>=-K;A=A[ok];Q=Q[ok]
    order=np.argsort(np.maximum(-Q,0).sum(axis=1),kind="stable")
    return A[order].astype(np.int8),Q[order].astype(np.int8)

covered=np.zeros(len(reps),dtype=bool)
known={p.astype(np.int8).tobytes() for p in X}
st=Counter();cores=[];moves=sha256();firsts=[]
with Solver(name="cadical195",bootstrap_with=base) as so:
    # First use the same cuts everywhere. Skip a model quickly if unresolved;
    # then concentrate kernel enumeration on the survivors.
    for phase in range(3):
        todo=np.flatnonzero(~covered);stphase=Counter()
        for ii in todo:
            if monotonic()-start>246:break
            if covered[ii]:continue
            m=int(masks[ii])
            for iteration in range(1 if phase==0 else 16):
                so.conf_budget((500,1200,6000)[phase])
                sat=so.solve_limited(assumptions=assumptions(m))
                if sat is False:
                    core=so.get_core() or []
                    a=sum(1<<(z-337) for z in core if z>0);b=sum(1<<(-z-337) for z in core if z<0)
                    assert m&a==a and m&b==0
                    covered|=((masks&a)==a)&((masks&b)==0);cores.append((a,b))
                    stphase["UNSAT"]+=1;break
                if sat is None:
                    stphase["budget"]+=1;break
                stphase["sat_model"]+=1
                if phase==0:break
                fam=family(m)
                if fam is None:break
                A,Q=fam
                model=np.array(so.get_model()[:336],dtype=np.int32)>0
                h=model.reshape(K,84).sum(axis=0).astype(np.int8)
                ok=np.flatnonzero(np.min(Q+h,axis=1)>=0)
                picked=0
                for j in ok:
                    p=A[j];key=p.tobytes()
                    if key in known:continue
                    known.add(key);moves.update(key)
                    for cl in move_clauses(p,Q[j]):so.add_clause(cl)
                    picked+=1
                    if picked==18:break
                stphase["new_moves"]+=picked
                if not picked:
                    stphase["unseparated_model"]+=1
                    if len(firsts)<5:firsts.append((reps[ii],len(ok)))
                    break
        st.update(stphase)
        print("phase",phase,dict(stphase),"certified",int(covered.sum()),"of",len(reps),
              "elapsed",round(monotonic()-start,1),flush=True)
        if covered.all() or monotonic()-start>246:break
print("unresolved by gap number",dict(Counter(sum(m.bit_count() for m in t) for t,ok in zip(reps,covered) if not ok)),
      "first unresolved", [t for t,y in zip(reps,covered) if not y][:18],"unseparated examples",firsts,
      "new exact displacement stream SHA256",moves.hexdigest(),
      "support core SHA256",sha256(repr(cores).encode()).hexdigest(),
      "coverage bitset SHA256",sha256(np.packbits(covered,bitorder="little").tobytes()).hexdigest())
```
