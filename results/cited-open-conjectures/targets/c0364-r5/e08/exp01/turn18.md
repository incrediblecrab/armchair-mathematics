```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from math import lcm
import ctypes as ct
import sysconfig, subprocess
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from pysat.solvers import Solver

# Close the two sparsest remaining orbit buckets (14 and 15 positive gaps).
# Compress each local SAT instance in the EXACT quotient by all forced-flat
# rhombi. Add every balance of two rhombi against two in that quotient,
# including one against two. A least-hive argument covers arbitrary widths.
start=monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:k for k,p in enumerate(V)}
inter=[vi[p] for p in V if min(p)>0 and sum(p)<8]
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
gaps=[(7*f+j,a,b) for f in range(3) for j in range(7) for k in [6-j if f==2 else j]
      for a,b in pairs[(E[f,k]-E[f,k+1]).tobytes()]]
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
hc=np.zeros((8499,84),dtype=np.uint8)
for z,(i,j,k) in enumerate(sorted(horn)):
    row=ES[0,i]+ES[1,j]-ES[2,k]
    res=linprog(np.zeros(84),A_eq=D.T,b_eq=row,bounds=(0,None),method="highs")
    assert res.success
    v=np.rint(res.x).astype(np.int32)
    assert v.min()>=0 and np.array_equal(v@D,row)
    hc[z]=v>0

cpp=r'''
#include <Python.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
struct M{array<U,8>b{};int cost=0,sign=0;};
extern "C" PyObject *cuts(int n,int d,int K,int cost,int *T){
    vector<M> ms,down,up;vector<int>q(n);int nw=(n+63)/64;
    assert(nw*K<=8);
    auto dfs=[&](auto&&self,int s,int sign)->void{
        if(s<d){
            self(self,s+1,sign);
            for(int j=0;j<n;j++)q[j]+=T[s*n+j];
            self(self,s+1,sign?sign:1);
            for(int j=0;j<n;j++)q[j]-=2*T[s*n+j];
            self(self,s+1,sign?sign:-1);
            for(int j=0;j<n;j++)q[j]+=T[s*n+j];return;
        }
        if(!sign)return;
        // Multiples are distinct displacements. Since coefficients before
        // scaling are nonzero ternary vectors, there are no duplicates.
        for(int scale=1;scale<=3;scale++){
            M m;m.sign=sign;
            for(int j=0;j<n;j++)if(q[j]<0){
                int v=-scale*q[j];if(v>K||(m.cost+=v)>cost)return;
                for(int k=0;k<v;k++)m.b[k*nw+j/64]|=1ULL<<(j%64);
            }
            assert(m.cost);ms.push_back(m);
            if(sign<0)break;
        }
    };dfs(dfs,0,0);
    sort(ms.begin(),ms.end(),[](auto&a,auto&b){
        if(a.sign!=b.sign)return a.sign<b.sign;
        if(a.cost!=b.cost)return a.cost<b.cost;return a.b<b.b;
    });
    auto sub=[&](const M&a,const M&b){
        for(int j=0;j<nw*K;j++)if(a.b[j]&~b.b[j])return false;return true;
    };
    vector<vector<int>>cls;
    int nv=K*n,pa=0,pb=0;
    for(const M&m:ms){
        bool skip=false;
        for(auto&z:down)if(sub(z,m)){skip=true;break;}
        if(skip)continue;
        if(m.sign>0){
            int k=0;for(auto&z:up)if(sub(z,m)&&++k>=3){skip=true;break;}
            if(skip)continue;
        }
        vector<int>c;
        for(int j=0;j<n;j++){int k=0;
            while(k<K && ((m.b[k*nw+j/64]>>(j%64))&1))k++;
            if(k)c.push_back(-(j+1+(k-1)*n));
        }
        if(m.sign<0){cls.push_back(move(c));down.push_back(m);continue;}
        up.push_back(m);int v=++nv,a=++nv,b=++nv;
        c.push_back(v);cls.push_back(move(c));cls.push_back({-v,a});
        if(pa){cls.push_back({-pa,a});cls.push_back({-pb,b});cls.push_back({-v,-pa,b});cls.push_back({-v,-pb});}
        pa=a;pb=b;
    }
    auto*r=PyList_New(cls.size());
    for(size_t i=0;i<cls.size();i++){auto&c=cls[i];auto*p=PyList_New(c.size());
        for(size_t j=0;j<c.size();j++)PyList_SET_ITEM(p,j,PyLong_FromLong(c[j]));
        PyList_SET_ITEM(r,i,p);
    }return r;
}
'''
def kernel(A):
    B=sp.Matrix(A).nullspace()
    Q=np.array([[int(lcm(*(int(v.q) for v in b))*v) for v in b] for b in B],dtype=np.int32)
    assert np.all(A@Q.T==0)
    return Q
def loss(m):
    q=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(q,q[1:]))
L=list(map(loss,range(128)));R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
def setup(t):
    m=t[0]|(t[1]<<7)|(t[2]<<14);zero=set()
    for i,a,b in gaps:
        if not (m>>i)&1:zero.update((a,b))
    while True:
        n=len(zero)
        for a,b,c,d in balances:
            if a in zero and b in zero:zero.update((c,d))
            if c in zero and d in zero:zero.update((a,b))
        if n==len(zero):break
    z=sorted(zero)
    Q=D@kernel(D[z]).T
    # ID 0 means the identically-zero linear form.
    ids={bytes(Q.shape[1]*4):0};proj=[];which=[]
    for i,r in enumerate(Q):
        k=r.astype("<i4").tobytes()
        if k not in ids:ids[k]=len(ids);which.append(i)
        proj.append(ids[k])
    n=len(which)
    P=np.vstack((np.zeros((1,Q.shape[1]),np.int32),Q[which]))
    sums=defaultdict(list)
    for a,b in combinations_with_replacement(range(n+1),2):
        sums[(P[a]+P[b]).tobytes()].append((a,b))
    relations=[(a,b,c,d) for g in sums.values() for (a,b),(c,d) in zip(g,g[1:])]
    # OR-project all Horn decompositions; repeated forms are counted only
    # once because this is a positivity condition, not a slack equation.
    h=np.zeros((8499,n),dtype=np.uint8)
    for i,j in enumerate(proj):
        if j:h[:,j-1]|=hc[:,i]
    packed=np.packbits(h,axis=1,bitorder="little")
    ms={int.from_bytes(r.tobytes(),"little") for r in packed}
    keep=[]
    for s in sorted(ms,key=lambda s:(s.bit_count(),s)):
        if not any((g&s)==g for g in keep):keep.append(s)
    clauses=[[j+1 for j in range(n) if (s>>j)&1] for s in keep]
    for i,a,b in gaps:
        if m>>i&1:clauses.append(sorted({proj[j] for j in (a,b) if proj[j]}))
    B=kernel(D[z][:,inter]);T=B@D[:,inter].T
    for i,j in enumerate(proj):
        if j:assert np.array_equal(T[:,i],T[:,which[j-1]])
        else:assert not np.any(T[:,i])
    return n,clauses,relations,np.ascontiguousarray(T[:,which],dtype=np.int32)

def formula(data,K,cost,lib):
    n,base,relations,T=data;cls=list(base);norm=set()
    for i in range(n):
        for k in range(1,K):cls.append([-(i+1+k*n),i+1+(k-1)*n])
    for a,b,c,d in relations:
        for a,b,c,d in ((a,b,c,d),(c,d,a,b)):
            for i in range(K+1 if a else 1):
                for j in range(K+1 if b else 1):
                    for k in range(max(1,i+j+1-K),min(i+j,K)+1):
                        l=i+j+1-k
                        v=tuple(sorted(set(([-(a+(i-1)*n)] if i else [])+([-(b+(j-1)*n)] if j else [])+
                                           ([c+(k-1)*n] if c else [])+([d+(l-1)*n] if d else []))))
                        if not any(-w in v for w in v):norm.add(v)
    cls+=list(map(list,sorted(norm)))
    cls+=lib.cuts(n,len(T),K,cost,T.ctypes.data)
    return cls

def proofcheck(cnf,proof):
    # Deletions can be omitted for RUP. A checked contradiction, not
    # merely a solver status or a digest, is required for this label.
    with Solver(name="m22",bootstrap_with=cnf) as s:
        for line in proof:
            if line.startswith("d"):continue
            vals=list(map(int,line.split()))
            assert vals[-1]==0
            c=vals[:-1]
            ok,_=s.propagate(assumptions=[-x for x in c])
            if ok:return False
            if not c:return True
            s.add_clause(c)
        return not s.propagate()[0]

with TemporaryDirectory(prefix="s9quot_") as name:
    wd=Path(name);(wd/"cuts.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-shared","-fPIC","-std=c++17","-I"+sysconfig.get_paths()["include"],
                    "cuts.cpp","-o","cuts.so"],cwd=wd,check=True)
    lib=ct.PyDLL(str(wd/"cuts.so"));lib.cuts.argtypes=[ct.c_int]*4+[ct.c_void_p];lib.cuts.restype=ct.py_object
    targets=sorted([t for t in reps if sum(x.bit_count() for x in t)>=14],
                   key=lambda t:(-sum(x.bit_count() for x in t),t))
    statuses={};hist=Counter();digest=sha256();first=None;uns=[];checked=0
    for j,t in enumerate(targets):
        if monotonic()-start>252:break
        d=setup(t);outcome="unresolved"
        for K,c,budget in [(1,15,3500),(2,24,16000),(3,45,30000)]:
            cnf=formula(d,K,c,lib)
            with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as so:
                so.conf_budget(budget);v=so.solve_limited()
                if v is not False:continue
                pr=so.get_proof() or []
            chk=proofcheck(cnf,pr)
            if chk:checked+=1
            outcome="checked" if chk else "UNSAT_not_RUP_replayed"
            dg=sha256(("\n".join(pr)+"\n").encode()).hexdigest()
            digest.update(f"{t}:{K}:{len(cnf)}:{dg}\n".encode())
            hist[K,outcome]+=1
            if first is None and pr:first=(t,K,len(cnf),len(pr),dg,chk)
            break
        if outcome=="unresolved":uns.append(t)
        statuses[t]=outcome
        if (j+1)%25==0:print("patterns",j+1,"checked",checked,"hist",sorted(hist.items()),
                                "elapsed",round(monotonic()-start,1),flush=True)
    print("bucket sizes",Counter(sum(x.bit_count() for x in t) for t in targets),
          "outcomes",sorted(Counter((sum(x.bit_count() for x in t),v) for t,v in statuses.items()).items()),
          "first nontrivial proof",first,"DRUP stream SHA256",digest.hexdigest(),
          "unresolved",uns[:40],"not attempted",len(targets)-len(statuses),
          "elapsed",round(monotonic()-start,1),flush=True)
```
