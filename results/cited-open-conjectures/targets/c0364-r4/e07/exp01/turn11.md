```python
import ctypes as C, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from pysat.solvers import Solver

# Pure SAT with a cutoff-free integer separation oracle. Two independent
# nullvectors mod 2 are a NECESSARY condition on the forced rows for d>=3
# after quotienting by the known reversible indicator U. Positive
# dependencies between rows certify which parity bits must vanish.
T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
co=[V[k] for k in I]
rows=[]; edges=[]
def oriented(a,b):
    if (b[0]-a[0],b[1]-a[1]) in [(0,1),(1,0),(1,1)]:return (a,b),1
    return (b,a),-1
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        P,Q,W,X=(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)
        if all(v in vi for v in (P,Q,W,X)):
            r=np.zeros(45,np.int32)
            for v,t in zip((P,Q,W,X),(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r); pairs=[]
            for e,f in [((P,Q),(W,X)),((P,W),(Q,X))]:
                e,sg=oriented(*e);f,sg2=oriented(*f);assert sg==sg2
                pairs.append((e,f) if sg==1 else (f,e))
            edges.append(pairs)
R=np.array(rows);D=np.ascontiguousarray(R[:,I]); allrows=np.arange(84)
eq=set()
for k in I:
    ix=np.flatnonzero(R[:,k]==1)
    for (a,b),(c,d) in itertools.combinations(itertools.combinations(ix,2),2):
        if len({a,b,c,d})==4 and np.array_equal(R[a]+R[b],R[c]+R[d]):
            eq.update(((a,b,c,d),(c,d,a,b)))
EQ=np.array(sorted(eq));A,B,F,G=EQ.T
r0=sp.Matrix(R[:,3:]);piv=list(r0.T.rref()[1]);inv=r0[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv)
inv=np.array(inv,dtype=np.int64)
adj=[set() for _ in I]
for k,(i,j) in enumerate(co):
    for l,(v,w) in enumerate(co):
        if (v-i,w-j) in {(0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)}:adj[k].add(l)
patch={(i,) for i in range(21)};library=[]
for size in range(1,8):
    for p in sorted(patch):
        v=np.zeros(21,np.int8);v[list(p)]=1
        library.extend((v,-v))
    if size<7:patch={tuple(sorted((*p,j))) for p in patch for i in p for j in adj[i] if j not in p}
W=np.array(library);DW=W@D.T.astype(np.int8)

src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <utility>
#include <cstdlib>
using namespace std;
vector<pair<int,int>> R[84];int cap,nodes,mode;
extern "C" void init(const int *D){
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)if(D[i*21+j])R[i].push_back({j,D[i*21+j]});}
long long dfs(const int*s,const int*u,int*w,array<int,21> l,array<int,21> h){
 if(++nodes>cap)return -1;
 bool change=true;while(change){change=false;for(int i=0;i<84;i++){
  int z=s[i];for(auto[j,b]:R[i])z+=(b>0?h[j]:-l[j]);if(z<0)return 0;
  for(auto[j,b]:R[i])if(b>0){int k=h[j]-z;if(k>l[j]){l[j]=k;change=true;}}
   else{int k=l[j]+z;if(k<h[j]){h[j]=k;change=true;}}}}
 int at=-1;
 for(int j=0;j<21;j++)if(l[j]<h[j]&&(at<0||h[j]-l[j]<h[at]-l[at]))at=j;
 if(at<0){if(mode)return 1;
  bool z=true,p=true,n=true;for(int j=0;j<21;j++){z&=l[j]==0;p&=l[j]==u[j];n&=l[j]==-u[j];}
  if(z||p||n)return 0;copy(l.begin(),l.end(),w);return 1;}
 int lo=l[at],hi=h[at];long long sum=0;
 for(int k=lo;k<=hi;k++){l[at]=h[at]=k;auto t=dfs(s,u,w,l,h);
  if(t<0||(!mode&&t))return t;sum+=t;}return sum;}
extern "C" long long solve(const int*s,const int*u,int*w,int limit,int count){
 int M=*max_element(s,s+84);if(M>10000)abort();array<int,21>l,h;
 l.fill(-20*M);h.fill(20*M);cap=limit;nodes=0;mode=count;return dfs(s,u,w,l,h);}
'''
tmp=tempfile.TemporaryDirectory();root=pathlib.Path(tmp.name);(root/"k.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",
                str(root/"k.cpp"),"-o",str(root/"k.so")],check=True)
lib=C.CDLL(str(root/"k.so"));ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
lib.init.argtypes=[ptr];lib.init.restype=None;lib.init(D)
lib.solve.argtypes=[ptr,ptr,ptr,C.c_int,C.c_int];lib.solve.restype=C.c_longlong
# Verify the simple box used above. Along any row the j horizontal
# differences are squeezed by bottom-edge differences by 8-j rhombi.
def delta(i,j):
    v=np.zeros(45,int);v[vi[i+1,j]]=1;v[vi[i,j]]=-1
    return v
rowset=set(map(tuple,R))
for j in range(1,8):
    for i in range(j):
        assert tuple(delta(i,j+1)-delta(i,j)) in rowset
        assert tuple(delta(i,j)-delta(i+1,j+1)) in rowset
        assert (i+1)*(8-j)<=20

def verified_q(q):
    f=[Fraction(float(x)).limit_denominator(10000) for x in q]
    m=math.lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(m//x.denominator) for x in f],dtype=object)
circuits=set()
# Generate cheap positive circuits from all equalities of lengths 2..4
# among the fixed-boundary normals. Their exact supports are transferable.
pair={}
for i in range(84):
    if not np.any(D[i]):circuits.add((i,))
    pair.setdefault(tuple(D[i]),[]).append((i,))
for i,j in itertools.combinations_with_replacement(range(84),2):
    pair.setdefault(tuple(D[i]+D[j]),[]).append((i,j))
for k,terms in pair.items():
    for a in terms:
        for b in pair.get(tuple(-np.array(k)),()):
            circuits.add(tuple(sorted(set(a+b))))
ordered=sorted(circuits,key=lambda x:(len(x),x));circuits=set()
for a in ordered:
    if not any(t in circuits for sz in range(1,len(a)) for t in itertools.combinations(a,sz)):
        circuits.add(a)
print("initial positive circuits",len(circuits),"move library",len(W),flush=True)

class Check:
    def __init__(self,mask):
        self.z=Solver(name="glucose42");self.N=0;self.clauses=0
        self.T=self.new();self.add([self.T])
        self.u=((mask>>np.arange(21))&1).astype(np.int32)
        self.g=D@self.u;self.m=np.abs(self.g);self.ts=[{} for _ in range(84)]
        p=int(np.flatnonzero(self.u)[0]);self.pl=self.new()
        self.V=[self.new() if i!=p else -self.T for i in range(21)]
        self.W=[self.new() if i!=p else -self.T for i in range(21)]
        self.add(self.V);self.add([self.pl]+self.W)
        self.add([self.pl]+[self.xor(x,y) for x,y in zip(self.V,self.W)])
        self.par=[]
        for r in D:
            x=self.parity([self.V[j] for j in np.flatnonzero(r)])
            y=self.parity([self.W[j] for j in np.flatnonzero(r)])
            self.par.append((x,y))
        # Open is a relaxed relative-interior support. Always-zero rows
        # annihilate BOTH mod-2 directions, except that in the plane case
        # v alone must annihilate all rows tight at the integer midpoint.
        self.open=[self.new() for _ in range(84)]
        for i,(x,y) in enumerate(self.par):
            s=self.ge(i,1);o=self.open[i]
            self.add([-x,o]);self.add([self.pl,-y,o]);self.add([-self.pl,-x,s])
            self.add([-s,o])
        for a in sorted(circuits):self.circ(a)
        # Necessary gradient comparisons with path length at most 36;
        # use transitive closure lazily, via positive circuits, below.
        for i in range(84):
            for k in range(1,4):self.ge(i,k)
        for i,j,k,l in EQ:
            for a in range(4):
                for b in range(4):
                    for c in range(min(3,a+b)):
                        d=a+b-c-1
                        if 0<=d<=2:
                            self.add([-self.ge(i,a),-self.ge(j,b),self.ge(k,c+1),self.ge(l,d+1)])
        neq=np.any(W!=self.u,axis=1)&np.any(W!=-self.u,axis=1)
        keys=set()
        for sg in (-1,0,1):
            req=np.maximum(0,-DW-self.m-sg*self.g)
            for rr in req[neq&(req.sum(1)<=9)]:
                keys.add(tuple((int(i),int(rr[i])) for i in np.flatnonzero(rr)))
        for k in sorted(keys,key=lambda x:(len(x),x)):
            self.add([-self.ge(i,int(self.m[i])+v) for i,v in k])
    def new(self):
        self.N+=1;return self.N
    def add(self,c):
        if self.T in c and self.clauses:return
        c=list(set(v for v in c if v!=-self.T))
        if any(-v in c for v in c):return
        self.z.add_clause(c);self.clauses+=1
    def xor(self,a,b):
        if a==b:return -self.T
        if a==-b:return self.T
        if abs(a)==self.T:return b if a<0 else -b
        if abs(b)==self.T:return a if b<0 else -a
        x=self.new()
        for c in ([a,b,-x],[-a,-b,-x],[a,-b,x],[-a,b,x]):self.add(c)
        return x
    def parity(self,vs):
        x=-self.T
        for v in vs:x=self.xor(x,v)
        return x
    def ge(self,i,k):
        i=int(i);k=int(k)
        if k<=self.m[i]:return self.T
        d=self.ts[i]
        if k not in d:
            old=sorted(d);v=self.new();d[k]=v
            below=[t for t in old if t<k];above=[t for t in old if t>k]
            if below:self.add([-v,d[below[-1]]])
            if above:self.add([-d[above[0]],v])
        return d[k]
    def circ(self,C):
        clause=[self.ge(i,1) for i in C]
        for i in C:self.add(clause+[-self.open[i]])
    def close(self):self.z.delete()

def candidate(s,u):
    h=np.r_[np.zeros(3,np.int64),inv@s[piv]];assert np.array_equal(R@h,s)
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    la=edge([(0,j) for j in range(9)]);mu=edge([(i,8) for i in range(9)]);nu=edge([(j,j) for j in range(9)])
    x=max(0,-min(la));y=max(0,-min(mu),-min(nu)-x)
    parts=tuple(tuple(v+k for v in t) for t,k in [(la,x),(mu,y),(nu,x+y)])
    assert all(min(t)>=0 and all(f>=g for f,g in zip(t,t[1:])) for t in parts)
    print("CANDIDATE",parts,"hive",h.tolist(),"base 0,+U,-U",u.tolist(),flush=True)
    laws={0,1}
    for scale in range(1,22):
        n=lib.solve(scale*s,u,np.empty(21,np.int32),100000000,1)
        print("stretch",scale,"exact" if n>=0 else "node limit",n,flush=True)
        if n<0:return
        if scale==1:assert n==3
        pred=[2*scale+1,math.comb(scale+2,2)]
        laws={i for i in laws if n==pred[i]}
        if not laws:return

def run(mask,budget):
    t0=time.monotonic();z=Check(mask);st=Counter();u=z.u
    try:
        while time.monotonic()-t0<budget:
            z.z.conf_budget(18000)
            sat=z.z.solve_limited()
            if sat is None:st["SAT conflict budget"]+=1;continue
            if not sat:st["UNSAT"]+=1;break
            model=set(z.z.get_model());st["models"]+=1
            s=np.array([max([int(z.m[i])]+[k for k,v in d.items() if v in model])
                        for i,d in enumerate(z.ts)],dtype=np.int32)
            w=np.empty(21,np.int32)
            r=lib.solve(s,u,w,120000,0)
            if r>0:
                assert min(s+D@w)>=0 and np.any(w) and not any(np.array_equal(w,t) for t in (u,-u))
                req=-D@w
                z.add([-z.ge(i,int(req[i])) for i in np.flatnonzero(req>z.m)])
                st["fourth cuts"]+=1;continue
            if r<0:st["offset budget"]+=1;break
            gaps=s[F]+s[G]-s[A]-s[B]
            if max(gaps)>0:
                for j in np.flatnonzero(gaps>0):
                    a,b,c,d=EQ[j];g=int(gaps[j]);k=(g+1)//2
                    z.add([-z.ge(c,s[c]),-z.ge(d,s[d]),z.ge(a,s[a]+k),z.ge(b,s[b]+g-k+1)])
                st["balance models"]+=1;continue
            # At a realizable three-point model, ask if all desired open
            # rows CAN be made strict. An exact positive dependence gives
            # a reusable clause; an exact inward vector validates a hit.
            ii=np.flatnonzero(s==0)
            wanted=np.array([z.open[i] in model for i in ii],dtype=int)
            N=D[ii];m=len(ii)
            sol=linprog(np.r_[np.zeros(21),-wanted],A_ub=np.c_[-N,np.eye(m)],
                        b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
            assert sol.success
            q=verified_q(-sol.ineqlin.marginals);dy=N.astype(object)@verified_q(sol.x[:21])
            assert min(q)>=0 and min(dy)>=0 and not np.any(N.T.astype(object)@q)
            if any((q>0)&wanted.astype(bool)):
                cc=tuple(map(int,ii[q>0]));circuits.add(cc);z.circ(cc)
                st["exact forced circuits"]+=1;continue
            # GF(2) rank can underestimate rational rank. Check it before
            # claiming a candidate. If necessary use a full support cut.
            N0=D[s==0];m=len(N0)
            sol=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-N0,np.eye(m)],
                        b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
            q=verified_q(-sol.ineqlin.marginals);dy=N0.astype(object)@verified_q(sol.x[:21])
            assert min(q)>=0 and min(dy)>=0 and not np.any(N0.T.astype(object)@q) and np.all((dy>0)==(q==0))
            dim=21-sp.Matrix(N0[q>0].tolist()).rank()
            lin=21-sp.Matrix(N0.tolist()).rank()
            if dim>=3 or lin>=2:
                candidate(s,u);st["triggered"]+=1;break
            z.add([z.ge(i,1) for i in ii]);st["support cuts"]+=1
    finally:z.close()
    print("mask",mask,dict(st),"seconds",round(time.monotonic()-t0,2),flush=True)
    return st
# Difficult nonsingleton orbits still open in turn 10; do not re-count
# the single-coordinate midpoint exclusions from turns 5 and 6.
targets=[3,6,7,10,11,14,18,19,22,23,24,26,28,30,31,46,56,62,63,72,74,75,78,
         88,92,110,120,136,138,139,142,144,146,147,148,149,152,154,158,159,
         176,190,200,208,212,216,218,222]
closed=[]
for mask in targets:
    left=277-(time.monotonic()-T)
    if left<2:break
    st=run(mask,min(12,left))
    if st["UNSAT"]:closed.append(mask)
    if st["triggered"]:break
print("complete additional orbit exclusions",closed,"learned circuit pool",len(circuits),
      "elapsed",round(time.monotonic()-T,2),flush=True)
tmp.cleanup()
```
