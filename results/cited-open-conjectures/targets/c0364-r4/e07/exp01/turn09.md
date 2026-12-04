```python
import ctypes as C, hashlib, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix

# Cutoff-free box search for the remaining signed-indicator midpoints.
# A fourth offset feasible after raising just one slack gives an UPPER
# bound on that slack in every base-three enlargement. Propagate these
# upper bounds through the exact balance equations before splitting.
T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
co=[V[k] for k in I]
rows=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        q=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in q):
            r=np.zeros(45,np.int32)
            for v,t in zip(q,(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r)
R=np.array(rows); D=np.ascontiguousarray(R[:,I])
eq=set()
for k in I:
    ix=np.flatnonzero(R[:,k]==1)
    for (a,b),(c,d) in itertools.combinations(itertools.combinations(ix,2),2):
        if len({a,b,c,d})==4 and np.array_equal(R[a]+R[b],R[c]+R[d]):
            eq.update(((a,b,c,d),(b,a,c,d),(c,d,a,b),(d,c,a,b)))
a,b,c,d=np.array(sorted(eq)).T
Q=np.zeros((len(a),84),np.int32)
for j,(i,k,l,m) in enumerate(zip(a,b,c,d)):Q[j,[i,k,l,m]]=[-1,-1,1,1]
assert not np.any(Q@R) and sp.Matrix(Q).rank()==42
M=sp.Matrix(R[:,3:]); piv=list(M.T.rref()[1]); inv=M[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv)
inv=np.array(inv,dtype=np.int64)
def iv(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([a.numerator*(t//a.denominator) for a in f],dtype=object),t

# Certified finite fiber bounds, not a bound on the boundary search.
rng=np.random.default_rng(7633)
du=[];di=[];den=[]
for tr in range(4):
    cost=np.ones(84) if not tr else rng.integers(1,20,84)
    for j in range(21):
        for sg in (-1,1):
            v=np.zeros(21,np.int32);v[j]=sg
            sol=linprog(cost,A_eq=-D.T,b_eq=v,bounds=(0,None),method="highs")
            assert sol.success
            q,t=iv(sol.x)
            assert min(q)>=0 and np.array_equal(-D.T.astype(object)@q,t*v)
            du.append(q);di.append(sg*(j+1));den.append(t)
du=np.array(du,np.int32);di=np.array(di,np.int32);den=np.array(den,np.int32)

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <utility>
#include <vector>
using namespace std;
using P=pair<int,int>;
struct B{uint64_t x[2]={0,0};void set(int i){x[i>>6]|=1ull<<(i&63);}};
struct Move{int m,sg;B one,two;};
vector<Move> moves; vector<P> row[84]; vector<vector<P>> cert;
vector<int> cd,ct; int visits,budget; bool counting;
extern "C" void init(const int *D,const int*codes,int nm,const int*q,const int*d,const int*t,int nc){
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)if(D[i*21+j])row[i].push_back({j,D[i*21+j]});
 for(int j=0;j<nm;j++){Move w;w.m=abs(codes[j]);w.sg=codes[j]>0?1:-1;
  for(int i=0;i<84;i++){int a=0;for(auto [k,b]:row[i])a-=w.sg*b*((w.m>>k)&1);
   if(a>0)w.one.set(i);if(a>1)w.two.set(i);}moves.push_back(w);}
 for(int j=0;j<nc;j++){vector<P> r;for(int i=0;i<84;i++)if(q[j*84+i])r.push_back({i,q[j*84+i]});
  cert.push_back(r);cd.push_back(d[j]);ct.push_back(t[j]);}
}
// Return 1 only for a verified fourth; otherwise tighten upper bounds
// if supplied. At each anchor the known midpoint mask is skipped.
int cheap(int mask,const int*s,int*hi){
 int g[84]; B f[3],g2[3];
 for(int i=0;i<84;i++){int x=0;for(auto [j,b]:row[i])x+=b*((mask>>j)&1);g[i]=x;
  if(s[i]<abs(x))abort();
  for(int j=0;j<3;j++){int t=s[i]+(j-1)*x;if(t>=1)f[j].set(i);if(t>=2)g2[j].set(i);}}
 for(const Move &w:moves)if(w.m!=mask)for(int j=0;j<3;j++){
  uint64_t x=(w.one.x[0]&~f[j].x[0])|(w.two.x[0]&~g2[j].x[0]);
  uint64_t y=(w.one.x[1]&~f[j].x[1])|(w.two.x[1]&~g2[j].x[1]);
  if(!x&&!y)return 1;
  if(!hi||(x&&y))continue;
  uint64_t z=x?x:y;if(z&(z-1))continue;
  int i=(x?0:64)+__builtin_ctzll(z);
  int req=1+(int)((w.two.x[i>>6]>>(i&63))&1)-(j-1)*g[i];
  hi[i]=min(hi[i],req-1);
 }
 for(int j:{-2,2}){int at=-1;
  for(int i=0;i<84;i++)if(s[i]+j*g[i]<0){if(at>=0){at=-2;break;}at=i;}
  if(at==-1)return 1;if(at>=0&&hi)hi[at]=min(hi[at],-j*g[at]-1);}
 return 0;
}
long long dfs(int mask,const int*s,array<int,21> l,array<int,21> h){
 if(++visits>budget)return -1;
 bool change=true;while(change){change=false;
  for(int i=0;i<84;i++){int a=s[i];for(auto [j,b]:row[i])a+=b>0?h[j]:-l[j];if(a<0)return 0;
   for(auto [j,b]:row[i])if(b>0){int k=h[j]-a;if(k>l[j]){l[j]=k;change=true;}}
    else{int k=l[j]+a;if(k<h[j]){h[j]=k;change=true;}}}}
 int at=-1;for(int i=0;i<21;i++)if(l[i]<h[i]&&(at<0||h[i]-l[i]<h[at]-l[at]))at=i;
 if(at<0){if(counting)return 1;
  bool z=true,p=true,n=true;for(int i=0;i<21;i++){int t=(mask>>i)&1;z&=l[i]==0;p&=l[i]==t;n&=l[i]==-t;}
  return !(z||p||n);}
 int lo=l[at],hi=h[at];long long sum=0;
 for(int k=lo;k<=hi;k++){l[at]=h[at]=k;long long t=dfs(mask,s,l,h);
  if(t<0||(!counting&&t))return t;sum+=t;}return sum;
}
extern "C" long long solve(int mask,const int*s,int cap,int ctmode){
 array<int,21> l,h; l.fill(-1000000000);h.fill(1000000000);
 for(size_t j=0;j<cert.size();j++){long long x=0;for(auto [i,b]:cert[j])x+=(long long)b*s[i];
  x/=ct[j];if(x>10000000)abort();int k=abs(cd[j])-1;
  if(cd[j]>0)h[k]=min(h[k],(int)x);else l[k]=max(l[k],-(int)x);}
 counting=ctmode;visits=0;budget=cap;return dfs(mask,s,l,h);
}
extern "C" int tighten(int m,const int*s,int*h){return cheap(m,s,h);}
extern "C" void screen(const int*m,int n,int*out){
 for(int j=0;j<n;j++){int s[84];for(int i=0;i<84;i++){int x=0;for(auto [k,b]:row[i])x+=b*((m[j]>>k)&1);s[i]=abs(x);}
 out[j]=cheap(m[j],s,nullptr)?2:(int)solve(m[j],s,25000,0);}
}
'''
adj=[set() for _ in I]
for k,(i,j) in enumerate(co):
    for l,(v,w) in enumerate(co):
        if (v-i,w-j) in {(0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)}:adj[k].add(l)
patch={(i,) for i in range(21)};codes=[]
for size in range(1,6):
    for p in sorted(patch):
        m=sum(1<<j for j in p);codes.extend((m,-m))
    if size<5:patch={tuple(sorted((*p,j))) for p in patch for i in p for j in adj[i] if j not in p}
codes=np.array(codes,np.int32)
tmp=tempfile.TemporaryDirectory();root=pathlib.Path(tmp.name)
(root/"b.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",
                str(root/"b.cpp"),"-o",str(root/"b.so")],check=True)
lib=C.CDLL(str(root/"b.so")); ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
lib.init.argtypes=[ptr,ptr,C.c_int,ptr,ptr,ptr,C.c_int];lib.init.restype=None
lib.screen.argtypes=[ptr,C.c_int,ptr];lib.screen.restype=None
lib.tighten.argtypes=[C.c_int,ptr,ptr];lib.tighten.restype=C.c_int
lib.solve.argtypes=[C.c_int,ptr,C.c_int,C.c_int];lib.solve.restype=C.c_longlong
lib.init(D,codes,len(codes),du,di,den,len(den))
masks=np.arange(1,1<<21,dtype=np.int32);rep=masks.copy()
for perm in itertools.permutations(range(3)):
    def rotate(i,j):
        t=(i,j-i,8-j);return t[perm[0]],8-t[perm[2]]
    g=[co.index(rotate(*v)) for v in co]
    small=np.arange(1024,dtype=np.int32);big=np.arange(2048,dtype=np.int32)
    l=sum(((small>>i)&1)<<g[i] for i in range(10))
    h=sum(((big>>i)&1)<<g[i] for i in range(11))
    np.minimum(rep,l[masks&1023]+h[masks>>10],out=rep)
reps,mult=np.unique(rep,return_counts=True)
status=np.empty(len(reps),np.int32)
lib.screen(reps,len(reps),status)
assert min(status)>=0
todo=np.flatnonzero(status==0)
digest=hashlib.sha256(reps[todo].astype("<u4").tobytes()).hexdigest()
assert digest=="05a4f0f15fd1e021e7e633c393c09cedd4fc18c15173aa010d44977d1287ed0b"
print("exact-three formal orbits",len(todo),"labeled",sum(mult[todo]),"replayed digest",digest,flush=True)

INF=100000000
stats=Counter(); cone_cache={}
def rank(A):
    return DomainMatrix.from_list(A.tolist(),sp.ZZ).rank() if len(A) else 0
def conecut(s):
    # Return None for a trigger, otherwise a sufficient subset of zero
    # rows for nontrigger. This applies also to nonrealizable box corners.
    idx=np.flatnonzero(s==0)
    if len(idx)<=19:return None
    key=tuple(map(int,idx))
    if key in cone_cache:return cone_cache[key]
    A=D[idx];m=len(A)
    z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
              b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
    assert z.success
    y,_=iv(z.x[:21]);q,_=iv(-z.ineqlin.marginals)
    w=A.astype(object)@y
    assert min(q)>=0 and min(w)>=0 and not np.any(A.T.astype(object)@q)
    assert np.all((w>0)==(q==0))
    forced=q>0
    dim=21-rank(A[forced])
    out=None
    if dim<=1:out=idx[forced]
    if dim==2 and np.any(~forced):
        # This strict row on y is independent of every forced row,
        # so the cone cannot contain the whole of its 2-D span.
        out=np.r_[idx[forced],idx[np.flatnonzero(~forced)[0]]]
    cone_cache[key]=out
    return out

def candidate(mask,s):
    h=np.r_[np.zeros(3,np.int64),inv@s[piv]]
    assert np.array_equal(R@h,s)
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    la=edge([(0,j) for j in range(9)]);mu=edge([(i,8) for i in range(9)]);nu=edge([(j,j) for j in range(9)])
    x=max(0,-min(la));y=max(0,-min(mu),-min(nu)-x)
    parts=tuple(tuple(v+k for v in t) for t,k in [(la,x),(mu,y),(nu,x+y)])
    assert all(min(t)>=0 and all(f>=g for f,g in zip(t,t[1:])) for t in parts)
    u=((mask>>np.arange(21))&1).tolist()
    print("TRIGGERED boundary",parts,"normalized hive",h.tolist(),"base offsets 0,+U,-U",u,flush=True)
    laws={0,1}
    for m in range(1,22):
        n=lib.solve(mask,m*s,150000000,1)
        if n<0:
            print("scale",m,"node budget exhausted",flush=True);break
        if m==1:assert n==3
        pred=[2*m+1,math.comb(m+2,2)]
        laws={i for i in laws if n==pred[i]}
        print("scale",m,"exact",n,"laws remaining",sorted(laws),flush=True)
        if not laws:break

def propagate(mask,lo,hi):
    while True:
        if np.any(lo>hi):return False
        if lib.tighten(mask,lo,hi):stats["patch fourth"]+=1;return False
        hlo=lo.copy(); hhi=hi.copy()
        # A+B=C+D. An infinite endpoint is a sentinel, never a
        # numerical bound from which a finite endpoint can be inferred.
        lower=np.where(hi[b]!=INF,lo[c]+lo[d]-hi[b],0)
        upper=np.where((hi[c]!=INF)&(hi[d]!=INF),hi[c]+hi[d]-lo[b],INF)
        np.maximum.at(lo,a,lower);np.minimum.at(hi,a,upper)
        if np.any(lo>hi):stats["interval contradiction"]+=1;return False
        if max(lo)>10000: return None
        if np.array_equal(lo,hlo) and np.array_equal(hi,hhi):return True

found=False
def visit(mask,lo,hi,depth,cnt,limit):
    global found
    if found or time.monotonic()-T>277 or cnt[0]>=limit or depth>=50:return False
    cnt[0]+=1
    ok=propagate(mask,lo,hi)
    if ok is False:return True
    if ok is None:return False
    r=lib.solve(mask,lo,40000,0)
    if r>0:stats["DFS fourth"]+=1;return True
    if r<0:stats["fiber node limit"]+=1;return False
    if conecut(hi) is not None:stats["upper support nontrigger"]+=1;return True
    gaps=lo[c]+lo[d]-lo[a]-lo[b]
    mx=int(max(gaps))
    if mx:
        # Cover the disjunction by two boxes; make them disjoint to avoid
        # replaying an overlap. Choose the most tightly bounded pair.
        choices=np.flatnonzero(gaps==mx)
        j=min(choices,key=lambda j:(min(hi[a[j]]-lo[a[j]],hi[b[j]]-lo[b[j]]),int(a[j])))
        i,k=int(a[j]),int(b[j])
        g=(mx+1)//2
        l1=lo.copy();l1[i]+=g
        l2=lo.copy();h2=hi.copy();h2[i]=min(h2[i],lo[i]+g-1);l2[k]+=mx-g+1
        stats["balance splits"]+=1
        return visit(mask,l1,hi.copy(),depth+1,cnt,limit) and visit(mask,l2,h2,depth+1,cnt,limit)
    cut=conecut(lo)
    if cut is None:
        candidate(mask,lo);found=True;return False
    # Balanced three-hive lower corner. A triggering enlargement MUST
    # open one of the certified rows. Test all single openings. If a
    # fourth is forced, its row may be frozen forever in the other cases.
    movable=[int(i) for i in cut if hi[i]>0]
    assert movable
    options=[]
    for i in movable:
        l=lo.copy();l[i]=1;h=hi.copy()
        t=propagate(mask,l,h)
        if t is False:hi[i]=0;continue
        if t is True and lib.solve(mask,l,12000,0)>0:hi[i]=0;continue
        options.append(i)
    for i in options:
        l=lo.copy();l[i]=1
        if not visit(mask,l,hi.copy(),depth+1,cnt,limit):return False
        hi[i]=0
    stats["balanced support splits closed"]+=1
    return True

open_set=set(map(int,todo)); totals=Counter()
for limit in (35,350,4000,40000):
    for j in rng.permutation(sorted(open_set)):
        if found or time.monotonic()-T>277:break
        mask=int(reps[j]);u=((mask>>np.arange(21))&1).astype(np.int32)
        s=np.abs(D@u)
        cnt=[0];ok=visit(mask,s,np.full(84,INF,np.int32),0,cnt,limit)
        totals["box nodes"]+=cnt[0]
        if ok:open_set.remove(int(j))
    print("budget per orbit",limit,"unresolved orbits",len(open_set),
          "unresolved labeled",sum(int(mult[j]) for j in open_set),
          "elapsed",round(time.monotonic()-T,2),flush=True)
    if not open_set or found or time.monotonic()-T>277:break
rest=sorted(int(reps[j]) for j in open_set)
print("remaining canonical masks",rest[:150],"total",len(rest),
      "SHA256",hashlib.sha256(np.array(rest,dtype="<u4").tobytes()).hexdigest())
print("box stats",dict(stats),dict(totals),"trigger found",found)
tmp.cleanup()
```
