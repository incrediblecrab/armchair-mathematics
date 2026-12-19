```python
import ctypes as C, hashlib, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix

T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
coords=[V[k] for k in I]
rows=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        vs=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in vs):
            r=np.zeros(45,np.int32)
            for v,t in zip(vs,(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r)
R=np.array(rows);D=np.ascontiguousarray(R[:,I])
eq=set()
for k in I:
    ix=np.flatnonzero(R[:,k]==1)
    for (a,b),(c,d) in itertools.combinations(itertools.combinations(ix,2),2):
        if len({a,b,c,d})==4 and np.array_equal(R[a]+R[b],R[c]+R[d]):
            eq.update(((a,b,c,d),(c,d,a,b)))
EQ=np.array(sorted(eq),np.int32)
A,B,F,G=EQ.T
Q=np.zeros((len(EQ),84),np.int32)
for j,(a,b,c,d) in enumerate(EQ):Q[j,[a,b,c,d]]=[-1,-1,1,1]
def rank(A):
    return DomainMatrix.from_list(A.tolist(),sp.ZZ).rank() if len(A) else 0
assert rank(Q)==42 and not np.any(Q@R)
r0=sp.Matrix(R[:,3:]);piv=list(r0.T.rref()[1]);inv=r0[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv)
inv=np.array(inv,dtype=np.int64)
def rational(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(t//x.denominator) for x in f],dtype=object),t

# Two independent coordinate-bound constructions. The second uses only
# telescoping rhombi: horizontal differences interlace with the bottom edge.
du=[];di=[];dt=[]
def dual(q,t,v):
    assert min(q)>=0 and np.array_equal(-D.T.astype(object)@q,t*v)
    du.append(q);di.append(int(np.flatnonzero(v)[0]+1)*int(v[np.flatnonzero(v)[0]]));dt.append(t)
rng=np.random.default_rng(7633)
for tr in range(3):
    cost=np.ones(84) if not tr else rng.integers(1,20,84)
    for j in range(21):
        for sg in (-1,1):
            v=np.zeros(21,np.int32);v[j]=sg
            sol=linprog(cost,A_eq=-D.T,b_eq=v,bounds=(0,None),method="highs")
            assert sol.success
            q,t=rational(sol.x);dual(q,t,v)
breakpoint_duals=len(du)
syms=[];rowidx={tuple(r):k for k,r in enumerate(R)}
for perm in itertools.permutations(range(3)):
    def rotate(v):
        i,j=v;t=(i,j-i,8-j)
        return t[perm[0]],8-t[perm[2]]
    vp=[vi[rotate(v)] for v in V]
    syms.append([coords.index(rotate(v)) for v in coords])
    rp=[rowidx[tuple(r[vp])] for r in R]
    def delta(i,j):
        v=np.zeros(45,np.int32);v[vi[i+1,j]]=1;v[vi[i,j]]=-1
        return v
    for j in range(2,8):
        for i in range(1,j):
            # Sum upper/lower bounds for horizontal differences from
            # the fixed left endpoint along this row.
            for sg in (-1,1):
                q=np.zeros(84,np.int32)
                for k in range(i):
                    x=k
                    for y in range(j,8):
                        xp=x+int(sg<0)
                        row=sg*(delta(xp,y+1)-delta(x,y))
                        q[rp[rowidx[tuple(row)]]]+=1
                        x=xp
                val=-D.T@q
                assert np.count_nonzero(val)==1 and val[np.flatnonzero(val)[0]]==sg
                dual(q,1,val)
du=np.array(du,np.int32);di=np.array(di,np.int32);dt=np.array(dt,np.int32)

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <utility>
#include <vector>
using namespace std;
using P=pair<int,int>;
struct B{uint64_t x[2]={0,0};void set(int i){x[i>>6]|=1ull<<(i&63);}};
struct M{int m,sg;B one,two;};
vector<M> moves;vector<P> rows[84];vector<vector<P>> cert;vector<int> cd,ct;
vector<array<int,4>> eqs;int sep;constexpr int INF=100000000;
extern "C" void setup(const int*D,const int*codes,int nm,const int*q,const int*d,const int*t,int nc,
 int split,const int*eq,int ne){
 sep=split;
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)if(D[i*21+j])rows[i].push_back({j,D[i*21+j]});
 for(int j=0;j<nm;j++){M w{};w.m=abs(codes[j]);w.sg=codes[j]>0?1:-1;
  for(int i=0;i<84;i++){int x=0;for(auto[k,b]:rows[i])x-=w.sg*b*((w.m>>k)&1);
   if(x>0)w.one.set(i);if(x>1)w.two.set(i);}moves.push_back(w);}
 for(int j=0;j<nc;j++){vector<P> r;for(int i=0;i<84;i++)if(q[j*84+i])r.push_back({i,q[j*84+i]});
  cert.push_back(r);cd.push_back(d[j]);ct.push_back(t[j]);}
 for(int i=0;i<ne;i++){array<int,4> a;copy(eq+4*i,eq+4*i+4,a.begin());eqs.push_back(a);}
}
inline int val(const int*w,int i){int z=0;for(auto[j,b]:rows[i])z+=b*w[j];return z;}
inline int bit(int m,int j){return (m>>j)&1;}
void verify(int m,const int*s,const int*w){
 bool z=true,p=true,n=true;for(int j=0;j<21;j++){z&=w[j]==0;p&=w[j]==bit(m,j);n&=w[j]==-bit(m,j);}
 if(z||p||n)abort();for(int i=0;i<84;i++)if(s[i]+val(w,i)<0)abort();
}
int patches(int m,const int*s,int*hi){
 int g[84];B f[3],h[3];
 for(int i=0;i<84;i++){int v=0;for(auto[j,b]:rows[i])v+=b*bit(m,j);g[i]=v;if(s[i]<abs(v))abort();
  for(int a=0;a<3;a++){int t=s[i]+(a-1)*v;if(t>=1)f[a].set(i);if(t>=2)h[a].set(i);}}
 for(const M&w:moves)if(w.m!=m)for(int a=0;a<3;a++){
  uint64_t x=(w.one.x[0]&~f[a].x[0])|(w.two.x[0]&~h[a].x[0]);
  uint64_t y=(w.one.x[1]&~f[a].x[1])|(w.two.x[1]&~h[a].x[1]);
  if(!x&&!y){int u[21];for(int j=0;j<21;j++)u[j]=(a-1)*bit(m,j)+w.sg*bit(w.m,j);
   verify(m,s,u);return 1;}
  if(!hi||(x&&y))continue;uint64_t z=x?x:y;if(z&(z-1))continue;
  int i=(x?0:64)+__builtin_ctzll(z);
  int need=1+int((w.two.x[i>>6]>>(i&63))&1)-(a-1)*g[i];
  hi[i]=min(hi[i],need-1);
 }
 return 0;
}
int nodes,cap,mode; // 0: a fourth point, 1: count all, 2: independent audit count.
long long dfs(int m,const int*s,array<int,21> l,array<int,21> h){
 if(++nodes>cap)return -1;
 bool change=true;while(change){change=false;for(int k=0;k<84;k++){
  int i=mode==2?83-k:k;int t=s[i];for(auto[j,b]:rows[i])t+=(b>0?h[j]:-l[j]);
  if(t<0)return 0;for(auto[j,b]:rows[i])if(b>0){int k=h[j]-t;if(l[j]<k){l[j]=k;change=true;}}
    else{int k=l[j]+t;if(h[j]>k){h[j]=k;change=true;}}
 }}
 int at=-1;for(int k=0;k<21;k++){int i=mode==2?20-k:k;
  if(l[i]<h[i]&&(at<0||h[i]-l[i]<h[at]-l[at]))at=i;}
 if(at<0){for(int i=0;i<84;i++)if(s[i]+val(l.data(),i)<0)abort();
  if(mode)return 1;bool z=true,p=true,n=true;for(int j=0;j<21;j++){
   z&=l[j]==0;p&=l[j]==bit(m,j);n&=l[j]==-bit(m,j);}if(z||p||n)return 0;
  verify(m,s,l.data());return 1;}
 int lo=l[at],hi=h[at];long long sum=0;
 for(int k=lo;k<=hi;k++){l[at]=h[at]=k;auto t=dfs(m,s,l,h);if(t<0||(!mode&&t))return t;sum+=t;}
 return sum;
}
extern "C" long long solve(int m,const int*s,int budget,int how){
 array<int,21> l,h;l.fill(-INF);h.fill(INF);
 for(int j=how==2?sep:0;j<(how==2?(int)cert.size():sep);j++){
  long long x=0;for(auto[i,b]:cert[j])x+=(long long)b*s[i];x/=ct[j];
  if(x>10000000)abort();int k=abs(cd[j])-1;if(cd[j]>0)h[k]=min(h[k],(int)x);else l[k]=max(l[k],-(int)x);}
 for(int i=0;i<21;i++)if(h[i]>=INF||l[i]<=-INF)abort();
 nodes=0;cap=budget;mode=how;return dfs(m,s,l,h);
}
extern "C" void screen(const int*ms,int n,int*out,int*audit){
 for(int j=0;j<n;j++){int m=ms[j],s[84];for(int i=0;i<84;i++){int v=0;
   for(auto[k,b]:rows[i])v+=b*bit(m,k);s[i]=abs(v);}
  int r=patches(m,s,nullptr)?2:int(solve(m,s,200000,0));out[j]=r;
  audit[j]=r==0?(int)solve(m,s,500000,2):-7;
 }}
// Each finite upper bound is either a one-missing-rhombus fourth-point
// certificate or an interval consequence of a balance equation.
extern "C" int prop(int m,int*lo,int*hi){
 for(int it=0;it<300;it++){
  int l0[84],h0[84];memcpy(l0,lo,sizeof l0);memcpy(h0,hi,sizeof h0);
  if(patches(m,lo,hi))return 1;
  for(auto e:eqs)for(int i=0;i<2;i++){
   int a=e[i],b=e[1-i],c=e[2],d=e[3];
   if(hi[b]<INF)lo[a]=max(lo[a],lo[c]+lo[d]-hi[b]);
   if(hi[c]<INF&&hi[d]<INF)hi[a]=min(hi[a],hi[c]+hi[d]-lo[b]);
   if(lo[a]>hi[a])return 2;
  }
  for(int i=0;i<84;i++){if(lo[i]>hi[i])return 2;if(lo[i]>5000)return -1;}
  if(!memcmp(l0,lo,sizeof l0)&&!memcmp(h0,hi,sizeof h0))return 0;
 }return -1;
}
'''
adj=[set() for _ in I]
for k,(i,j) in enumerate(coords):
    for l,(v,w) in enumerate(coords):
        if (v-i,w-j) in {(0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)}:adj[k].add(l)
patch={(i,) for i in range(21)};codes=[]
for size in range(1,6):
    for p in sorted(patch):
        m=sum(1<<j for j in p);codes.extend((m,-m))
    if size<5:patch={tuple(sorted((*p,j))) for p in patch for i in p for j in adj[i] if j not in p}
codes=np.array(codes,np.int32)
tmp=tempfile.TemporaryDirectory();root=pathlib.Path(tmp.name)
(root/"s.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",
                str(root/"s.cpp"),"-o",str(root/"s.so")],check=True)
lib=C.CDLL(str(root/"s.so"))
ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
def signature(n,args,result):
    f=getattr(lib,n);f.argtypes=args;f.restype=result
    return f
ci=C.c_int
signature("setup",[ptr,ptr,ci,ptr,ptr,ptr,ci,ci,ptr,ci],None)(
    D,codes,len(codes),du,di,dt,len(dt),breakpoint_duals,EQ,len(EQ))
solve=signature("solve",[ci,ptr,ci,ci],C.c_longlong)
prop=signature("prop",[ci,ptr,ptr],ci)
screen=signature("screen",[ptr,ci,ptr,ptr],None)
masks=np.arange(1,1<<21,dtype=np.int32);rep=masks.copy()
for g in syms:
    small=np.arange(1024,dtype=np.int32);big=np.arange(2048,dtype=np.int32)
    l=sum(((small>>i)&1)<<g[i] for i in range(10))
    h=sum(((big>>i)&1)<<g[10+i] for i in range(11))
    np.minimum(rep,l[masks&1023]+h[masks>>10],out=rep)
reps,mult=np.unique(rep,return_counts=True)
status=np.empty(len(reps),np.int32);audit=status.copy()
screen(reps,len(reps),status,audit)
todo=np.flatnonzero(status==0)
def digest(x):return hashlib.sha256(np.asarray(x,dtype="<u4").tobytes()).hexdigest()
print("formal outcomes",dict(zip(*np.unique(status,return_counts=True))),
      "audit counts for all formal-three claims",dict(zip(*np.unique(audit[todo],return_counts=True))),
      "formal-three labeled",int(mult[todo].sum()),"actual list SHA256",digest(reps[todo]),
      "first masks",reps[todo][:24].tolist(),"seconds",round(time.monotonic()-T,2),flush=True)
assert np.all(audit[todo]==3) and np.all(status>=0)

INF=100000000;stats=Counter();cone_cache={}
def conecut(s):
    idx=np.flatnonzero(s==0)
    if len(idx)<=19:return None
    key=tuple(map(int,idx))
    if key in cone_cache:return cone_cache[key]
    A0=D[idx];m=len(A0)
    z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A0,np.eye(m)],
              b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
    assert z.success
    y,_=rational(z.x[:21]);q,_=rational(-z.ineqlin.marginals)
    ay=A0.astype(object)@y
    assert min(q)>=0 and min(ay)>=0 and not np.any(A0.T.astype(object)@q) and np.all((ay>0)==(q==0))
    forced=q>0;d=21-rank(A0[forced]);out=None
    if d<=1:out=idx[forced]
    if d==2 and np.any(~forced):out=np.r_[idx[forced],idx[np.flatnonzero(~forced)[0]]]
    cone_cache[key]=out
    return out

def report_candidate(mask,s):
    h=np.r_[np.zeros(3,np.int64),inv@s[piv]]
    assert np.array_equal(R@h,s)
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    la=edge([(0,j) for j in range(9)]);mu=edge([(i,8) for i in range(9)]);nu=edge([(j,j) for j in range(9)])
    x=max(0,-min(la));y=max(0,-min(mu),-min(nu)-x)
    parts=tuple(tuple(v+k for v in t) for t,k in [(la,x),(mu,y),(nu,x+y)])
    assert all(min(t)>=0 and all(f>=g for f,g in zip(t,t[1:])) for t in parts)
    print("TRIGGERED boundary",parts,"normalized hive",h.tolist(),
          "base 0,+U,-U with U",((mask>>np.arange(21))&1).tolist(),flush=True)
    laws={0,1}
    for m in range(1,22):
        n=solve(mask,m*s,120000000,2)
        print("scale",m,"exact" if n>=0 else "node limit",n,flush=True)
        if n<0:return
        if m==1:assert n==3
        pred=[2*m+1,math.comb(m+2,2)]
        laws={i for i in laws if n==pred[i]}
        if not laws:return

found=False
def visit(mask,lo,hi,depth,cnt,limit):
    global found
    if found or time.monotonic()-T>277 or cnt[0]>=limit or depth>=65:return False
    cnt[0]+=1
    bound=prop(mask,lo,hi)
    if bound>0:stats["fourth or inconsistent box"]+=1;return True
    if bound<0:return False
    r=solve(mask,lo,150000,0)
    if r>0:stats["general fourth"]+=1;return True
    if r<0:return False
    if conecut(hi) is not None:stats["upper support"]+=1;return True
    gaps=lo[F]+lo[G]-lo[A]-lo[B];mx=int(max(gaps))
    if mx:
        best=None
        for j in np.flatnonzero(gaps==mx)[:6]:
            i,k=int(A[j]),int(B[j]);v=(mx+1)//2
            l1=lo.copy();h1=hi.copy();l1[i]+=v
            l2=lo.copy();h2=hi.copy();h2[i]=min(h2[i],lo[i]+v-1);l2[k]+=mx-v+1
            r1=prop(mask,l1,h1);r2=prop(mask,l2,h2)
            if r1<=0 and solve(mask,l1,3000,0)>0:r1=1
            if r2<=0 and solve(mask,l2,3000,0)>0:r2=1
            score=int(r1>0)+int(r2>0)
            if score==2:stats["both balance branches excluded"]+=1;return True
            if best is None or score>best[0]:best=(score,r1,l1,h1,r2,l2,h2)
        _,r1,l1,h1,r2,l2,h2=best
        return (r1>0 or visit(mask,l1,h1,depth+1,cnt,limit)) and (r2>0 or visit(mask,l2,h2,depth+1,cnt,limit))
    cut=conecut(lo)
    if cut is None:
        report_candidate(mask,lo);found=True;return False
    movable=[int(i) for i in cut if hi[i]>0]
    assert movable
    options=[]
    for i in movable:
        l=lo.copy();l[i]=1;h=hi.copy()
        p=prop(mask,l,h)
        if p>0 or solve(mask,l,10000,0)>0:hi[i]=0
        else:options.append(i)
    for i in options:
        l=lo.copy();l[i]=1
        if not visit(mask,l,hi.copy(),depth+1,cnt,limit):return False
        hi[i]=0
    stats["balanced support splits closed"]+=1
    return True

open_set=set(map(int,todo))
for limit in (30,250,2500,30000):
    for j in rng.permutation(sorted(open_set)):
        if found or time.monotonic()-T>277:break
        mask=int(reps[j]);u=((mask>>np.arange(21))&1).astype(np.int32)
        cnt=[0]
        if visit(mask,np.abs(D@u),np.full(84,INF,np.int32),0,cnt,limit):open_set.remove(int(j))
        stats["nodes"]+=cnt[0]
    print("budget",limit,"unresolved orbits",len(open_set),"unresolved labeled",
          sum(int(mult[j]) for j in open_set),"elapsed",round(time.monotonic()-T,2),flush=True)
    if not open_set or found or time.monotonic()-T>277:break
rest=sorted(int(reps[j]) for j in open_set)
print("remaining masks",rest[:150],"of",len(rest),"SHA256",digest(rest),"outcomes",dict(stats),
      "candidate",found,flush=True)
tmp.cleanup()
```
