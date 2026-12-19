```python
import ctypes as C, itertools, math, shutil, subprocess, tempfile, pathlib, time, hashlib
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Exhaust all signed-indicator midpoint shapes, not a sample of pivot classes.
# If the formal minimum has only three offsets, use exact balance disjunctions
# to test whether a fourth is forced at every realizable enlargement.
T = time.monotonic()
V = [(i,j) for j in range(9) for i in range(j+1)]
vi = {v:k for k,v in enumerate(V)}
I = [k for k,(i,j) in enumerate(V) if 0<i<j<8]
co = [V[k] for k in I]
rows = []
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        q = [(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in q):
            r = np.zeros(45,np.int32)
            for v,t in zip(q,(-1,1,1,-1)): r[vi[v]] = t
            rows.append(r)
R = np.array(rows)
D = np.ascontiguousarray(R[:,I])
eqs = set()
for i in I:
    ix = np.flatnonzero(R[:,i]==1)
    for left,right in itertools.combinations(itertools.combinations(ix,2),2):
        if not (set(left)&set(right)) and np.array_equal(R[list(left)].sum(0),R[list(right)].sum(0)):
            eqs.add(tuple(map(int,left+right)))
            eqs.add(tuple(map(int,right+left)))
EQ = np.array(sorted(eqs),dtype=np.int32)
Q = np.zeros((len(EQ),84),dtype=np.int32)
for k,(a,b,c,d) in enumerate(EQ): Q[k,[a,b,c,d]] = [-1,-1,1,1]
assert sp.Matrix(Q).rank()==42 and not np.any(Q@R)
r0=sp.Matrix(R[:,3:]); piv=list(r0.T.rref()[1]); inv=r0[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv)
inv=np.array(inv,dtype=np.int64)

# Every coordinate bound used by the integer enumerator is proved by a
# nonnegative, exactly checked dual multiplier, valid for arbitrary s.
rng=np.random.default_rng(7633)
duals=[]; dirs=[]; den=[]
for trial in range(6):
    cost=np.ones(84) if not trial else rng.integers(1,20,84)
    for i in range(21):
        for sg in (-1,1):
            v=np.zeros(21,dtype=np.int32); v[i]=sg
            sol=linprog(cost,A_eq=-D.T,b_eq=v,bounds=(0,None),method="highs")
            assert sol.success
            fs=[Fraction(float(x)).limit_denominator(10000) for x in sol.x]
            t=math.lcm(*(f.denominator for f in fs))
            q=np.array([f.numerator*(t//f.denominator) for f in fs],dtype=np.int64)
            assert min(q)>=0 and np.array_equal(-D.T@q,t*v)
            duals.append(q); dirs.append(sg*(i+1)); den.append(t)
duals=np.ascontiguousarray(duals,dtype=np.int32)
dirs=np.array(dirs,np.int32); den=np.array(den,np.int32)

# A fast exact bounded-integer oracle. Apart from the explicitly reported
# node limit, a negative result is exhaustive. The prefilter uses actual
# signed offsets at the midpoint and both endpoints.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <utility>
using namespace std;
using P=pair<int,int>;
struct B {uint64_t x[2]={0,0};void set(int i){x[i>>6]|=1ull<<(i&63);}};
bool sub(const B&a,const B&b){return !(a.x[0]&~b.x[0]) && !(a.x[1]&~b.x[1]);}
struct Move{int mask,sg; B one,two;};
vector<Move> moves;
vector<P> row[84];
vector<vector<P>> certs;
vector<int> cd,ct;
extern "C" void init(const int *D,const int *ms,int nm,const int*q,const int*d,const int*t,int nc){
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)if(D[21*i+j])row[i].push_back({j,D[21*i+j]});
 for(int j=0;j<nm;j++){Move m;m.sg=ms[j]>0?1:-1;m.mask=abs(ms[j]);
  for(int i=0;i<84;i++){int a=0;for(auto [k,b]:row[i])a-=m.sg*b*((m.mask>>k)&1);
   if(a>0)m.one.set(i);if(a>1)m.two.set(i);}
  moves.push_back(m);}
 for(int j=0;j<nc;j++){vector<P> r;for(int i=0;i<84;i++)if(q[j*84+i])r.push_back({i,q[j*84+i]});
  certs.push_back(r);cd.push_back(d[j]);ct.push_back(t[j]);}
}
int calls,lim;
int dfs(int mask,const int*s,array<int,21> l,array<int,21> h,int *out){
 if(++calls>lim)return -1;
 bool change=true;
 while(change){change=false;for(int i=0;i<84;i++){int a=s[i];for(auto [j,b]:row[i])a+=b>0?h[j]:-l[j];
  if(a<0)return 0;
  for(auto [j,b]:row[i])if(b>0){int k=h[j]-a;if(k>l[j]){l[j]=k;change=true;}}
    else{int k=l[j]+a;if(k<h[j]){h[j]=k;change=true;}}
 }}
 int at=-1;
 for(int j=0;j<21;j++)if(l[j]<h[j]&&(at<0||h[j]-l[j]<h[at]-l[at]))at=j;
 if(at<0){bool z=true,plus=true,minus=true;for(int j=0;j<21;j++){int u=(mask>>j)&1;
  z&=l[j]==0;plus&=l[j]==u;minus&=l[j]==-u;}
  if(!z&&!plus&&!minus){copy(l.begin(),l.end(),out);return 1;}return 0;}
 int a=l[at],b=h[at];for(int k=a;k<=b;k++){l[at]=h[at]=k;
  int answer=dfs(mask,s,l,h,out);if(answer)return answer;}return 0;
}
extern "C" int check(int mask,const int*s,int*out,int budget){
 int g[84];B f[3],g2[3];for(int i=0;i<84;i++){g[i]=0;for(auto [j,b]:row[i])g[i]+=b*((mask>>j)&1);
  if(s[i]<abs(g[i]))abort();
  for(int a=0;a<3;a++){int h=s[i]+(a-1)*g[i];if(h>=1)f[a].set(i);if(h>=2)g2[a].set(i);}}
 for(const Move &m:moves)if(m.mask!=mask)for(int a=0;a<3;a++)if(sub(m.one,f[a])&&sub(m.two,g2[a])){
  for(int j=0;j<21;j++)out[j]=(a-1)*((mask>>j)&1)+m.sg*((m.mask>>j)&1);return 2;}
 array<int,21> l,h;l.fill(-100000000);h.fill(100000000);
 for(size_t j=0;j<certs.size();j++){int a=0;for(auto [k,b]:certs[j])a+=b*s[k];a/=ct[j];
  int i=abs(cd[j])-1;if(cd[j]>0)h[i]=min(h[i],a);else l[i]=max(l[i],-a);}
 calls=0;lim=budget;return dfs(mask,s,l,h,out);
}
extern "C" void batch(const int*masks,int n,const int*D,int *status,int budget){
 for(int z=0;z<n;z++){int m=masks[z],s[84],out[21];for(int i=0;i<84;i++){
  int x=0;for(auto [j,b]:row[i])x+=b*((m>>j)&1);s[i]=abs(x);}
  int r=check(m,s,out,budget);
  if(r>0){bool a=false,b=false,c=false;for(int j=0;j<21;j++){int u=(m>>j)&1;
    a|=out[j]!=0;b|=out[j]!=u;c|=out[j]!=-u;}
   if(!(a&&b&&c))abort();
   for(int i=0;i<84;i++){int x=s[i];for(auto [j,b]:row[i])x+=b*out[j];if(x<0)abort();}}
  status[z]=r;}
}
'''
adj=[set() for _ in I]
for k,(i,j) in enumerate(co):
    for l,(a,b) in enumerate(co):
        if (a-i,b-j) in {(0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)}:adj[k].add(l)
patch={(i,) for i in range(21)}; libmoves=[]
for size in range(1,6):
    for p in sorted(patch):
        mask=sum(1<<j for j in p); libmoves.extend((mask,-mask))
    if size<5:patch={tuple(sorted((*p,j))) for p in patch for i in p for j in adj[i] if j not in p}
libmoves=np.array(libmoves,np.int32)
tmp=tempfile.TemporaryDirectory()
root=pathlib.Path(tmp.name); (root/"e.cpp").write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
assert cc,"A C++ compiler is needed for the exhaustive integer oracle"
subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC",str(root/"e.cpp"),"-o",str(root/"e.so")],check=True)
lib=C.CDLL(str(root/"e.so"))
ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
lib.init.argtypes=[ptr,ptr,C.c_int,ptr,ptr,ptr,C.c_int];lib.init.restype=None
lib.batch.argtypes=[ptr,C.c_int,ptr,ptr,C.c_int];lib.batch.restype=None
lib.check.argtypes=[C.c_int,ptr,ptr,C.c_int];lib.check.restype=C.c_int
lib.init(D,libmoves,len(libmoves),duals,dirs,den,len(den))
syms=[]
for perm in itertools.permutations(range(3)):
    def rotate(i,j):
        a=(i,j-i,8-j);return a[perm[0]],8-a[perm[2]]
    syms.append([co.index(rotate(*v)) for v in co])
masks=np.arange(1,1<<21,dtype=np.int32)
rep=masks.copy()
for g in syms:
    small=np.arange(1024,dtype=np.int32); big=np.arange(2048,dtype=np.int32)
    a=sum(((small>>i)&1)<<g[i] for i in range(10))
    b=sum(((big>>i)&1)<<g[10+i] for i in range(11))
    np.minimum(rep,a[masks&1023]+b[masks>>10],out=rep)
reps,mult=np.unique(rep,return_counts=True)
status=np.full(len(reps),-2,np.int32)
print("indicator shapes up to sign",len(masks),"triangle symmetry orbits",len(reps),
      "exact dual bounds",len(den),"setup seconds",round(time.monotonic()-T,2),flush=True)
for ks in np.array_split(np.arange(len(reps)),48):
    if time.monotonic()-T>185:break
    z=np.empty(len(ks),np.int32)
    lib.batch(np.ascontiguousarray(reps[ks]),len(ks),D,z,25000);status[ks]=z
stats=Counter(); weighted=Counter()
for r in np.unique(status):
    k=status==r;stats[int(r)]=int(k.sum());weighted[int(r)]=int(mult[k].sum())
print("formal minimum status (-2 untested,-1 node cap,0 exactly 3,1 DFS fourth,2 patch fourth)",
      "orbits",dict(stats),"labeled",dict(weighted),"seconds",round(time.monotonic()-T,2),flush=True)
todo=np.flatnonzero(status==0)
print("exact-three formal-mask list SHA256, little-endian uint32",
      hashlib.sha256(reps[todo].astype("<u4").tobytes()).hexdigest(),flush=True)

def integer_oracle(mask,s):
    w=np.zeros(21,np.int32)
    r=lib.check(int(mask),s,w,15000)
    if r>0:
        u=((mask>>np.arange(21))&1)
        assert np.any(w) and not np.array_equal(w,u) and not np.array_equal(w,-u) and min(s+D@w)>=0
    return r
def intval(v):
    f=[Fraction(float(x)).limit_denominator(10**6) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([a.numerator*(t//a.denominator) for a in f],dtype=object)
def cone(s):
    A=D[s==0];m=len(A)
    if not m:return 21,21
    z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
              b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
    assert z.success
    y=intval(z.x[:21]);q=intval(-z.ineqlin.marginals);ay=A.astype(object)@y
    assert min(ay)>=0 and min(q)>=0 and not np.any(A.T.astype(object)@q) and np.all((ay>0)==(q==0))
    return 21-sp.Matrix(A[q>0]).rank(),21-sp.Matrix(A).rank()
def boundary(h):
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    a=edge([(0,j) for j in range(9)]);b=edge([(i,8) for i in range(9)]);c=edge([(j,j) for j in range(9)])
    x=max(0,-min(a));y=max(0,-min(b),-min(c)-x)
    parts=tuple(tuple(v+k for v in t) for t,k in [(a,x),(b,y),(c,x+y)])
    assert all(min(t)>=0 and all(f>=g for f,g in zip(t,t[1:])) for t in parts)
    return parts

# If m_a+m_b<m_c+m_d then any realizable enlargement must raise a or b.
# For gap g, branch on raising a by ceil(g/2) or b by floor(g/2)+1.
# An exhausted split tree excludes the whole orbit at ALL partition sizes.
out=Counter();coverage=Counter();nodes=Counter();sample=Counter();candidate=None
def visit(mask,s,depth,cache):
    global candidate
    ky=(s.tobytes(),depth)
    if ky in cache:return cache[ky]
    nodes["visited"]+=1
    r=integer_oracle(mask,s) if depth else 0
    if r>0:return True
    if r<0:nodes["oracle limit"]+=1;return False
    gaps=Q@s;g=int(max(gaps))
    if g==0:
        h=np.r_[np.zeros(3,np.int64),inv@s[piv]]
        assert np.array_equal(R@h,s)
        if sum(sample.values())<120 or depth==0:
            d,l=cone(s);sample[d,l]+=1
            if d>=3 or l>=2:
                u=((mask>>np.arange(21))&1)
                candidate=(boundary(h),h.tolist(),u.tolist(),d,l)
                print("TRIGGERED EXACT BASE THREE",candidate,flush=True)
        nodes["balanced exactly-three leaf"]+=1
        return False
    if depth>=6:return False
    # Prefer a split where each child immediately forces some simple move.
    # This heuristic affects only branch order, not coverage.
    options=np.flatnonzero(gaps==g)[:5]
    best=None
    for i in options:
        a,b,_,_=EQ[i];sa=s.copy();sb=s.copy();sa[a]+=(g+1)//2;sb[b]+=g//2+1
        ra=integer_oracle(mask,sa);rb=integer_oracle(mask,sb)
        score=int(ra>0)+int(rb>0)
        if score==2:cache[ky]=True;return True
        if best is None or score>best[0]:best=(score,sa,sb,ra,rb)
    _,sa,sb,ra,rb=best
    ok=(ra>0 or visit(mask,sa,depth+1,cache)) and (rb>0 or visit(mask,sb,depth+1,cache))
    cache[ky]=ok
    return ok

# Interleave all orbit sizes, rather than consuming the budget on one corner.
for k in rng.permutation(todo):
    if time.monotonic()-T>275 or candidate is not None:break
    mask=int(reps[k]);u=((mask>>np.arange(21))&1).astype(np.int32);s=np.abs(D@u)
    ok=visit(mask,s,0,{})
    out[ok]+=1;coverage[ok]+=int(mult[k])
print("balance-split additional full exclusions vs unresolved",dict(out),
      "labeled",dict(coverage),"tree nodes",dict(nodes),"balanced sampled (span,lineality)",dict(sample))
print("total certified fourth at every realizable enlargement, labeled",
      weighted[1]+weighted[2]+coverage[True],"of",len(masks),"candidate",candidate,
      "seconds",round(time.monotonic()-T,2),flush=True)
tmp.cleanup()
```
