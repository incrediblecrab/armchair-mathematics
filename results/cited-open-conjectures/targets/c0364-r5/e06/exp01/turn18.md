```python
from itertools import combinations, permutations
from functools import cache
from fractions import Fraction
from math import lcm, comb
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes, subprocess, time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import ITotalizer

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
clauses=[]
for h in H:
    z=linprog(np.ones(84),A_eq=R.T,b_eq=h,bounds=(0,None),method="highs-ds")
    assert z.success
    q=np.rint(z.x).astype(np.int64)
    if np.any(q@R!=h):
        q,d=integral(z.x);assert np.array_equal(q@R,d*h)
    assert min(q)>=0
    clauses.append([int(i)+1 for i in np.flatnonzero(q)])
def lit(i,t):return 84*(int(t)-1)+int(i)+1
B=3
for i in range(84):
    for t in (2,3):clauses.append([-lit(i,t),lit(i,t-1)])
for i in ii:
    for j in range(3):
        a,b,c,d=(inc[i][s%6] for s in (j,j+1,j+3,j+4))
        assert np.array_equal(R[a]+R[b],R[c]+R[d])
        for p,q,u,v in [(a,b,c,d),(c,d,a,b)]:
            for x in range(4):
                for y in range(4):
                    for z in range(max(0,x+y-B),min(B,x+y)):
                        clauses.append(([-lit(p,x)] if x else [])+([-lit(q,y)] if y else [])+
                                       [lit(u,z+1),lit(v,x+y-z)])
gvar=253
for i,(a,b) in enumerate(gap):
    g=gvar+i
    clauses.extend([[-g,lit(a,1),lit(b,1)],[-lit(a,1),g],[-lit(b,1),g]])
with ITotalizer(lits=[-(gvar+i) for i in range(21)],ubound=12,top_id=gvar+20) as cnt:
    clauses+=cnt.cnf.clauses
    bound=list(cnt.rhs); top=cnt.top_id
def fresh():
    global top
    top+=1
    return top
# One canonical gap pattern per tensor-factor permutation and simultaneous
# duality orbit. This does not assume those symmetries preserve hive heights.
blocks=[list(reversed(list(range(gvar+7*i,gvar+7*i+7)))) for i in range(3)]
orig=sum(blocks,[])
for z in (blocks,[b[::-1] for b in blocks]):
    for perm in permutations(z):
        target=sum(perm,[])
        if target==orig:continue
        eq=None
        for a,b in zip(orig,target):
            if a==b:continue
            pre=[] if eq is None else [-eq]
            clauses.append(pre+[-a,b])
            e=fresh()
            clauses.append(pre+[-a,-b,e]);clauses.append(pre+[a,b,e])
            eq=e

src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <cstdlib>
#include <cstdint>
using namespace std;
using U=uint64_t;
constexpr int NW=(1<<21)/64;
static U bad[2][2][84][NW];
static vector<int> seed[2][85];
extern "C" int init(const int *rs){
 static unsigned char cnt[2][1<<21]{};
 for(int i=0;i<84;i++){
  const int*t=rs+4*i;
  for(unsigned w=1;w<(1u<<21);w++){
   int v=int((w>>t[0])&1)+int((w>>t[1])&1)-int((w>>t[2])&1)-int((w>>t[3])&1);
   if(v){bad[v>0][abs(v)-1][i][w>>6]|=U(1)<<(w&63);cnt[v>0][w]++;}
  }
 }
 for(int s=0;s<2;s++)for(int w=1;w<(1<<21);w++)if(cnt[s][w]<=12)seed[s][cnt[s][w]].push_back(w);
 return NW;
}
extern "C" int seeds(int s,int *out,int n){
 int k=0;for(auto &a:seed[s])for(int w:a){out[k++]=w;if(k==n)return k;}return k;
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
rot=[]
for perm in permutations(range(3)):
    mp=[]
    for i in ii:
        x,y=V[i];coords=(x,y,8-x-y)
        mp.append(ii.index(at[coords[perm[0]],coords[perm[1]]]))
    rot.append(mp)
def images(w):
    seq=[i for i in range(21) if w>>i&1]
    return {sum(1<<p[i] for i in seq) for p in rot}
def req(w,s):
    v=np.array([w>>i&1 for i in range(21)],dtype=np.int64)
    d=T@v*(1 if s==0 else -1)
    return [-lit(j,-d[j]) for j in np.flatnonzero(d<0)]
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

with TemporaryDirectory() as td, Solver(name="cadical195",bootstrap_with=clauses) as sat:
    p=Path(td)/"moves.cc";p.write_text(src);so=str(Path(td)/"moves.so")
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(p),"-o",so],check=True)
    lib=ctypes.CDLL(so);ptr=ctypes.c_void_p
    lib.init.argtypes=[ptr];lib.findmoves.argtypes=[ptr,ctypes.c_int,ptr,ctypes.c_int]
    lib.seeds.argtypes=[ctypes.c_int,ptr,ctypes.c_int]
    tab=np.array([[ii.index(v) if v in ii else 21 for v in row] for row in rr],dtype=np.int32)
    assert lib.init(tab.ctypes.data)==32768
    # Store all discovered downward moves in ONE balanced at-most-two
    # counter. Any three feasible moves now conflict, not just triples that
    # happened to be seen together in a previous SAT model.
    seen=[set(),set()]
    ledger={}
    def node(z):
        if z in ledger:return ledger[z]
        a=fresh();b=fresh() if z<(1<<21) else None
        ledger[z]=(a,b)
        if z>1:
            pa,pb=node(z//2);sat.add_clause([-a,pa])
            if b is not None:sat.add_clause([-b,pb])
            sib=ledger.get(z^1)
            if sib:
                sa,sb=sib;sat.add_clause([-a,-sa,pb])
                if sb is not None:sat.add_clause([-a,-sb])
                if b is not None:sat.add_clause([-b,-sa])
        return a,b
    def insert(w,s):
        if w in seen[s]:return
        seen[s].add(w);q=req(w,s)
        if s:q.append(node((1<<21)+w)[0])
        sat.add_clause(q)
    out=np.zeros(6144,dtype=np.int32)
    for s,lim in [(0,2048),(1,len(out))]:
        n=lib.seeds(s,out.ctypes.data,lim)
        for w in out[:n]:insert(int(w),s)
    print("seed moves up/down",list(map(len,seen)),"clauses",sat.nof_clauses(),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    # Strict boundaries with at most h zero gaps. Already covered h=0,1
    # are included as an independent replay of the dense result.
    stop=False
    for holes in range(2,11):
        rounds=0;farkas=0;timeout_steps=0
        while time.monotonic()-start<242:
            sat.conf_budget(30000)
            ok=sat.solve_limited(assumptions=[-bound[holes]])
            if ok is None:
                timeout_steps+=1
                continue
            if not ok:
                print("UNSAT at most",holes,"zero gaps; exact top layer",comb(21,holes),
                      "ordered patterns; cumulative",sum(comb(21,i) for i in range(holes+1)),
                      "separation models",rounds,"Farkas",farkas,"move pools",list(map(len,seen)),
                      "time",round(time.monotonic()-start,1),flush=True)
                break
            rounds+=1
            model={i for i in sat.get_model() if i>0}
            sl=np.array([sum(lit(i,t) in model for t in range(1,4)) for i in range(84)],dtype=np.int32)
            did=False
            for s in (0,1):
                n=lib.findmoves(sl.ctypes.data,s,out.ctypes.data,40)
                if n<(1 if s==0 else 3):continue
                old=len(seen[s])
                for w in out[:n]:
                    for h in images(int(w)):insert(h,s)
                assert len(seen[s])>old
                did=True;break
            if did:continue
            cut,x=obstruction(sl)
            if cut is not None:
                sat.add_clause(cut);farkas+=1;continue
            print("rational obstruction-resistant bucket, not an integral counterexample; zero gaps",
                  [i for i in range(21) if gvar+i not in model],"slacks",sl.tolist(),
                  "anchored hive",x,flush=True)
            stop=True;break
        else:
            print("unfinished at",holes,"zero gaps; separation models",rounds,
                  "budget yields",timeout_steps,"Farkas",farkas,"move pools",list(map(len,seen)),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
            break
        if stop:break
```
