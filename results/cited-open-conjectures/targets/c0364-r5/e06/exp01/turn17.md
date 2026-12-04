```python
from itertools import combinations, product, permutations
from functools import cache
from fractions import Fraction
from math import lcm
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes, subprocess, time
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.solvers import Solver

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
T=np.ascontiguousarray(R[:,ii]); gap=[];D=[]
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
    f=[Fraction(float(x)).limit_denominator(1000000) for x in v]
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
print("exact Horn decompositions",len(horn),flush=True)

B=3
def lit(i,t):return 84*(int(t)-1)+int(i)+1
clauses=horn[:]
for i in range(84):
    for t in range(2,B+1):clauses.append([-lit(i,t),lit(i,t-1)])
for i in ii:
    for j in range(3):
        a,b,c,d=(inc[i][s%6] for s in (j,j+1,j+3,j+4))
        assert np.array_equal(R[a]+R[b],R[c]+R[d])
        for p,q,u,v in [(a,b,c,d),(c,d,a,b)]:
            for x,y in product(range(B+1),repeat=2):
                for z in range(max(0,x+y-B),min(B,x+y)):
                    clauses.append(([-lit(p,x)] if x else [])+([-lit(q,y)] if y else [])+
                                   [lit(u,z+1),lit(v,x+y-z)])
gvar=84*B+1
for i,(a,b) in enumerate(gap):
    g=gvar+i
    clauses.extend([[-g,lit(a,1),lit(b,1)],[-lit(a,1),g],[-lit(b,1),g]])

# Inverted bitsets of indicator moves. Querying first intersects every
# threshold condition for the proposed slack buckets, then extracts set bits.
src=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int NW=(1<<21)/64;
static U bad[2][2][84][NW];
extern "C" int init(const int *rs){
 for(int i=0;i<84;i++){
  const int*t=rs+4*i;
  for(unsigned w=1;w<(1u<<21);w++){
   int v=int((w>>t[0])&1)+int((w>>t[1])&1)-int((w>>t[2])&1)-int((w>>t[3])&1);
   if(v)bad[v>0][abs(v)-1][i][w>>6]|=U(1)<<(w&63);
  }
 }
 return NW;
}
extern "C" int findmoves(const int *sl,int sign,int *out,int n){
 const U *p[168];int np=0,k=0;
 for(int i=0;i<84;i++)if(sl[i]==0)p[np++]=bad[sign][0][i];
 for(int i=0;i<84;i++)if(sl[i]<2)p[np++]=bad[sign][1][i];
 for(int j=0;j<NW;j++){
  U x=j?~U(0):~U(1);
  for(int z=0;z<np && x;z++)x&=~p[z][j];
  while(x){int i=__builtin_ctzll(x);x&=x-1;out[k++]=64*j+i;if(k==n)return k;}
 }
 return k;
}
'''
free=[i for i,p in enumerate(V) if p not in [(0,0),(1,0),(0,1)]]
Rf=R[:,free]
def obstruction(sl):
    L=[];rhs=[];cond=[]
    for j,s in enumerate(map(int,sl)):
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

rev=[int(f'{i:07b}'[::-1],2) for i in range(128)]
@cache
def orbit(w):
    t=(w&127,w>>7&127,w>>14)
    return {p[0]+(p[1]<<7)+(p[2]<<14) for z in (t,tuple(rev[x] for x in t)) for p in permutations(z)}
def condmove(v):
    d=T@v
    return frozenset(lit(j,-d[j]) for j in np.flatnonzero(d<0))
@cache
def req(w,s):
    return condmove((1 if s==0 else -1)*np.array([w>>i&1 for i in range(21)]))
def small_general(sl):
    # A numerical solver merely proposes integral displacements. Every used
    # displacement is rounded and checked by exact integer rhombus arithmetic.
    con=LinearConstraint(T,-sl,np.inf)
    found={}
    eye21=np.eye(21)
    for obj in [np.ones(21),-np.ones(21),*eye21,*(-eye21)]:
        r=milp(-obj,integrality=np.ones(21),bounds=Bounds(-8,8),constraints=con,
               options={"time_limit":0.4})
        if r.x is None:continue
        v=np.rint(r.x).astype(np.int64)
        if not v.any() or np.min(T@v+sl)<0:continue
        if v.sum()>0:return [condmove(v)]
        found[tuple(v)]=condmove(v)
        if len(found)==3:return list(found.values())
    return []

with TemporaryDirectory() as td, Solver(name="cadical195",bootstrap_with=clauses) as sat:
    p=Path(td)/"moves.cc";p.write_text(src);so=str(Path(td)/"moves.so")
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(p),"-o",so],check=True)
    lib=ctypes.CDLL(so);ptr=ctypes.c_void_p
    lib.init.argtypes=[ptr];lib.findmoves.argtypes=[ptr,ctypes.c_int,ptr,ctypes.c_int]
    tab=np.array([[ii.index(v) if v in ii else 21 for v in row] for row in rr],dtype=np.int32)
    assert lib.init(tab.ctypes.data)==32768
    # Precut all connected upward moves of at most five sites.
    adj=[sum(1<<j for j,t in enumerate(ii) if V[t] in [add(V[v],d) for d in dirs]) for v in ii]
    level={1<<i for i in range(21)}
    for size in range(1,6):
        nxt=set()
        for w in level:
            sat.add_clause([-x for x in req(w,0)])
            f=0;t=w
            while t:
                b=t&-t;t-=b;f|=adj[b.bit_length()-1]
            f&=~w
            while f:
                b=f&-f;f-=b;nxt.add(w|b)
        level=nxt
    out=np.zeros(24,dtype=np.int32);stats=Counter();cores=set();survivors=0
    def investigate(w):
        ass=[gvar+i for i in range(21) if w>>i&1]
        while time.monotonic()-start<238:
            if not sat.solve(assumptions=ass):
                core=sum(1<<(x-gvar) for x in sat.get_core() or [])
                cores.update(orbit(core))
                return "proved",tuple(i for i in range(21) if core>>i&1)
            model=set(x for x in sat.get_model() if x>0)
            sl=np.array([sum(lit(i,t) in model for t in range(1,B+1)) for i in range(84)],dtype=np.int32)
            n=lib.findmoves(sl.ctypes.data,0,out.ctypes.data,len(out))
            if n:
                for a in out[:n]:sat.add_clause([-x for x in req(int(a),0)])
                stats["upward cuts"]+=n;continue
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
                sat.add_clause(cut);stats["exact Farkas cuts"]+=1;continue
            more=small_general(sl)
            if more:
                sat.add_clause([-a for a in frozenset.union(*more)])
                stats["general displacement cuts"]+=1;continue
            return "rational bucket model ONLY",(sl.tolist(),x)
        return "time limit",None
    full=(1<<21)-1
    for ns in range(21,11,-1):
        tested=covered=0;seen=set()
        for holes in combinations(range(21),21-ns):
            w=full^sum(1<<i for i in holes)
            if w in seen:continue
            o=orbit(w);seen.update(o)
            if any(w&c==c for c in cores):
                covered+=len(o);continue
            key,info=investigate(w);tested+=1
            if key=="proved":covered+=len(o)
            elif key.startswith("rational"):survivors+=1
            if tested<=2 or key!="proved":
                print("gaps",ns,"missing",holes,key,info,"cuts",dict(stats),
                      "elapsed",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>=238 or survivors>=2:break
        print("positive gaps",ns,"SAT queries",tested,"ordered patterns proved",covered,
              "learned oriented sufficient gap sets",len(cores),flush=True)
        if time.monotonic()-start>=238 or survivors>=2:break
```
