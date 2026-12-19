```python
from itertools import combinations, product
from functools import cache
from fractions import Fraction
from math import lcm
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, ctypes, time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Dense-support complement to the sparse semigroup covers. Choose the
# integral hive maximizing the sum of its internal heights. No upward
# indicator displacement is possible there. If three downward displacements
# are possible, its boundary itself supplies the required four-hive cut.
start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
at={v:i for i,v in enumerate(V)}
eye=np.eye(45,dtype=np.int64)
def add(a,b,j=1):return (a[0]+j*b[0],a[1]+j*b[1])
dirs=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
inc=[[-1]*6 for _ in V]; rr=[];R=[]
for a,b in zip(dirs[:3],dirs[1:4]):
    for i,x in enumerate(V):
        y,z=add(x,a),add(x,b); t=add(y,b)
        if y not in at or z not in at or t not in at:continue
        j=dirs.index((z[0]-y[0],z[1]-y[1]))
        inc[at[y]][j]=inc[at[z]][(j+3)%6]=len(R)
        rr.append([at[y],at[z],i,at[t]])
        R.append(eye[at[y]]+eye[at[z]]-eye[i]-eye[at[t]])
R=np.array(R)
ii=[j for j,(x,y) in enumerate(V) if x*y and x+y<8]
gap=[];D=[]
for a,b in zip([(0,0),(8,0),(0,8)],[(1,0),(-1,1),(0,-1)]):
    L=[at[add(a,b,j)] for j in range(9)]
    D.append(np.diff(eye[L],axis=0))
    for j in range(1,8):
        x=[r for r in inc[L[j]] if r>=0]
        assert np.array_equal(R[x].sum(0),2*eye[L[j]]-eye[L[j-1]]-eye[L[j+1]])
        gap.append(x)
D=np.array(D)
@cache
def lr2(p,q,v):
    if any(x>y for x,y in zip(p,v)) or any(x>y for x,y in zip(q,v)):return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i],p[i],-1)]
    used=[0]*len(q); dat={}; n=0
    def visit(s):
        nonlocal n
        if s==len(cells):n+=1;return
        i,j=cells[s]
        for x in range(dat.get((i-1,j),-1)+1,dat.get((i,j+1),i)+1):
            if used[x]==q[x] or x and used[x]==used[x-1]:continue
            dat[i,j]=x;used[x]+=1;visit(s+1);used[x]-=1;del dat[i,j]
            if n==2:return
    visit(0);return n
H=[]
for r in range(1,8):
    by={}
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        by.setdefault(sum(p),[]).append((list(I),p))
    for a,L in by.items():
        for b,Q in by.items():
            for I,p in L:
                for J,q in Q:
                    for K,t in by.get(a+b,()):
                        if lr2(p,q,t)==1:H.append(D[0,I].sum(0)+D[1,J].sum(0)+D[2,[7-i for i in K]].sum(0))
assert len(H)==8499
def integral(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    d=lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(d//x.denominator) for x in f],dtype=object),d
horn=[]
for h in H:
    z=linprog(np.ones(84),A_eq=R.T,b_eq=h,bounds=(0,None),method="highs-ds")
    assert z.success
    q=np.rint(z.x).astype(np.int64)
    if np.any(q@R!=h):
        q,d=integral(z.x);assert np.array_equal(q@R,d*h)
    assert min(q)>=0
    horn.append([int(i)+1 for i in np.flatnonzero(q)])
print("strict Horn clauses via exact nonnegative slack decompositions",len(horn),
      "length histogram",dict(sorted(Counter(map(len,horn)).items())),"seconds",round(time.monotonic()-start,1),flush=True)

# Each threshold bit has exact meaning for actual integer hives; the highest
# bucket is unbounded. Rounded-down pair sums give necessary balance clauses.
B=3
def lit(i,t):return 84*(t-1)+i+1
clauses=horn[:]
for i in range(84):
    for t in range(2,B+1):clauses.append([-lit(i,t),lit(i,t-1)])
for i in ii:
    for j in range(3):
        a,b,c,d=(inc[i][s%6] for s in (j,j+1,j+3,j+4))
        assert np.array_equal(R[a]+R[b],R[c]+R[d])
        for p,q,u,v in [(a,b,c,d),(c,d,a,b)]:
            for x,y in product(range(B+1),repeat=2):
                if not x+y:continue
                for z in range(max(0,x+y-B),min(B,x+y)):
                    # p>=x, q>=y gives u>=z+1 or v>=x+y-z.
                    clauses.append(([-lit(p,x)] if x else [])+([-lit(q,y)] if y else [])+
                                   [lit(u,z+1),lit(v,x+y-z)])
gvar=84*B+1
for i,(a,b) in enumerate(gap):
    g=gvar+i
    clauses.extend([[-g,lit(a,1),lit(b,1)],[-lit(a,1),g],[-lit(b,1),g]])

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
using M=unsigned __int128;
struct Move{M a,b;int w;};
vector<Move> moves[2];
int rs[84][4];
extern "C" int init(const int *t){
 for(int i=0;i<84;i++)for(int j=0;j<4;j++)rs[i][j]=t[4*i+j];
 int total=0;
 for(unsigned w=1;w<(1u<<21);w++){
  M a[2]{},b[2]{};int cost[2]{};
  for(int j=0;j<84;j++){auto&r=rs[j];int v=0;
   for(int k=0;k<4;k++)v+=(k<2?1:-1)*int((w>>r[k])&1u);
   if(v){int s=v>0;M bit=M(1)<<j;if(v==2 || v==-2)b[s]|=bit;else a[s]|=bit;cost[s]+=abs(v);}
  }
  for(int s=0;s<2;s++)moves[s].push_back({a[s],b[s],int(w)});
 }
 for(auto&v:moves)stable_sort(v.begin(),v.end(),[](auto&x,auto&y){
  auto pop=[](M a){return __builtin_popcountll((uint64_t)a)+__builtin_popcountll((uint64_t)(a>>64));};
  return pop(x.a)+pop(x.b)<pop(y.a)+pop(y.b);});
 return moves[0].size();
}
extern "C" int findmoves(const int *sl,int sign,int *out,int n){
 M a=0,b=0;for(int j=0;j<84;j++){if(sl[j]>=1)a|=M(1)<<j;if(sl[j]>=2)b|=M(1)<<j;}
 int k=0;for(auto&r:moves[sign])if(!(r.a&~a) && !(r.b&~b)){out[k++]=r.w;if(k==n)break;}return k;
}
'''
free=[i for i,p in enumerate(V) if p not in [(0,0),(1,0),(0,1)]]
Rf=R[:,free]
def obstruction(sl):
    L=[];rhs=[];cond=[]
    for j,s in enumerate(sl):
        L.append(Rf[j]);rhs.append(s);cond.append(lit(j,s) if s else 0)
        if s<B:
            L.append(-Rf[j]);rhs.append(-s);cond.append(-lit(j,s+1))
    A=np.array(L); b=np.array(rhs)
    z=linprog(np.r_[np.zeros(42),1.],A_ub=np.column_stack([-A,-np.ones(len(A))]),b_ub=-b,
              bounds=[(None,None)]*42+[(0,None)],method="highs-ds")
    assert z.success
    if z.fun<1e-8:
        x,d=integral(z.x[:-1]);assert np.all(A@x>=b*d)
        return None,(list(map(int,x)),d)
    u,_=integral(-z.ineqlin.marginals)
    assert min(u)>=0 and u@b>0 and not np.any(u@A)
    return [-a for a,t in zip(cond,u) if a and t],None

with TemporaryDirectory() as td, Solver(name="cadical195",bootstrap_with=clauses) as sat:
    p=Path(td)/"moves.cc";p.write_text(src);so=str(Path(td)/"moves.so")
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(p),"-o",so],check=True)
    lib=ctypes.CDLL(so);ptr=ctypes.c_void_p
    lib.init.argtypes=[ptr];lib.findmoves.argtypes=[ptr,ctypes.c_int,ptr,ctypes.c_int]
    tab=np.array([[ii.index(v) if v in ii else 21 for v in row] for row in rr],dtype=np.int32)
    assert lib.init(tab.ctypes.data)==2**21-1
    Rint=R[:,ii]
    @cache
    def req(w,s):
        x=np.array([w>>i&1 for i in range(21)])
        d=(1 if s==0 else -1)*(Rint@x)
        return frozenset(lit(j,int(-d[j])) for j in np.flatnonzero(d<0))
    # Seed with single-site and small connected moves; all other indicators
    # are separated lazily against the current SAT model.
    for i in range(21):
        sat.add_clause([-x for x in req(1<<i,0)])
    out=np.zeros(30,dtype=np.int32); stats=Counter(); cores=[];survivors=0
    def investigate(w):
        ass=[gvar+i for i in range(21) if w>>i&1]
        while time.monotonic()-start<230:
            if not sat.solve(assumptions=ass):
                core=tuple(x-gvar for x in sat.get_core() or [])
                cores.append(core)
                return "proved; sufficient positive gaps",core
            model=set(x for x in sat.get_model() if x>0)
            sl=np.array([sum(lit(i,t) in model for t in range(1,B+1)) for i in range(84)],dtype=np.int32)
            n=lib.findmoves(sl.ctypes.data,0,out.ctypes.data,len(out))
            if n:
                for a in out[:n]:sat.add_clause([-x for x in req(int(a),0)])
                stats["upward cuts"]+=n
                continue
            n=lib.findmoves(sl.ctypes.data,1,out.ctypes.data,len(out))
            if n>=3:
                u=[req(int(a),1) for a in out[:n]]
                for j in range(2,n):
                    for i,k in ((0,1),(j-2,j-1)) if j>2 else ((0,1),):
                        sat.add_clause([-a for a in u[i]|u[k]|u[j]])
                        stats["three-move cuts"]+=1
                continue
            cut,x=obstruction(sl)
            if cut is not None:
                sat.add_clause(cut);stats["exact Farkas cuts"]+=1
                continue
            return "rational bucket model; not a counterexample",(sl.tolist(),x)
        return "time limit",None
    full=(1<<21)-1
    for ns in [21,20,19,18]:
        tested=covered=0
        for holes in combinations(range(21),21-ns):
            w=full^sum(1<<i for i in holes)
            if any(all(w>>j&1 for j in c) for c in cores):
                covered+=1;continue
            key,info=investigate(w);tested+=1
            if key.startswith("proved"):covered+=1
            elif key.startswith("rational"):survivors+=1
            if tested<=2 or key=="time limit":
                print("gaps",ns,"missing",holes,key,info,"cuts",dict(stats),
                      "elapsed",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>=230 or survivors>=3:break
        print("positive-gap threshold",ns,"tested",tested,"covered incl. core reuse",covered,
              "learned cores",len(cores),flush=True)
        if time.monotonic()-start>=230 or survivors>=3:break
```
