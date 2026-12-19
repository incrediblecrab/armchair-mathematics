```python
import ctypes as C, hashlib, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Noncollinear base triples with a unit edge. Normalize them to
# 0,e_p,w+t*e_p, where w_p=0. Test EVERY signed projected indicator w,
# including disconnected ones, and every integer lift t. No boundary cutoff.
T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
co=[V[k] for k in I]
rows=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        vs=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in vs):
            r=np.zeros(45,np.int32)
            for v,t in zip(vs,(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r)
R=np.array(rows);D=np.ascontiguousarray(R[:,I]);rowidx=set(map(tuple,R))
eq=set()
for k in I:
    ix=np.flatnonzero(R[:,k]==1)
    for (a,b),(c,d) in itertools.combinations(itertools.combinations(ix,2),2):
        if len({a,b,c,d})==4 and np.array_equal(R[a]+R[b],R[c]+R[d]):
            eq.update(((a,b,c,d),(c,d,a,b)))
EQ=np.array(sorted(eq),np.int32)
Q=np.zeros((len(EQ),84),np.int32)
for i,(a,b,c,d) in enumerate(EQ):Q[i,[a,b,c,d]]=[-1,-1,1,1]
M=sp.Matrix(R[:,3:]);piv=list(M.T.rref()[1]);inv=M[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv) and sp.Matrix(Q).rank()==42 and not np.any(Q@R)
inv=np.array(inv,dtype=np.int64)
def delta(i,j):
    v=np.zeros(45,int);v[vi[i+1,j]]=1;v[vi[i,j]]=-1;return v
for j in range(1,8):
    for i in range(j):
        assert tuple(delta(i,j+1)-delta(i,j)) in rowidx and tuple(delta(i,j)-delta(i+1,j+1)) in rowidx
        assert (i+1)*(8-j)<=20
sym=[]
for perm in itertools.permutations(range(3)):
    def rotate(v):
        i,j=v;q=(i,j-i,8-j);return q[perm[0]],8-q[perm[2]]
    sym.append([co.index(rotate(v)) for v in co])
reps=sorted({min(g[p] for g in sym) for p in range(21)})

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using V=array<int,21>;using S=array<int,84>;using E=array<int,4>;using Mask=unsigned __int128;
int nr[84],idx[84][4],coef[84][4],mat[84][21];vector<E> eqs;
struct Move{int m,sg;Mask a=0,b=0;};vector<Move> moves;
vector<array<int,4>> pending;vector<S> balanced;vector<array<int,4>> labels;
int p0,sign0,mask0,t0;V e,u;int nodes,cap,mode;long long stat[9];
inline int dot(int i,const V&v){int z=0;for(int k=0;k<nr[i];k++)z+=coef[i][k]*v[idx[i][k]];return z;}
extern "C" void setup(const int*D,const int*eq,int ne,const int*codes,int nm){
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)if((mat[i][j]=D[i*21+j])){
  int k=nr[i]++;idx[i][k]=j;coef[i][k]=D[i*21+j];}
 for(int i=0;i<ne;i++){E a;copy(eq+4*i,eq+4*i+4,a.begin());eqs.push_back(a);}
 for(int i=0;i<nm;i++){Move m;m.m=abs(codes[i]);m.sg=codes[i]>0?1:-1;V v{};
  for(int j=0;j<21;j++)v[j]=m.sg*((m.m>>j)&1);
  for(int j=0;j<84;j++){int t=-dot(j,v);if(t>0)m.a|=(Mask)1<<j;if(t>1)m.b|=(Mask)1<<j;if(t>2)abort();}
  moves.push_back(m);}
}
bool fourth(const V&z){if(z==e||z==u)return false;for(int a:z)if(a)return true;return false;}
bool cheap(const S&s){
 Mask f[3]={},h[3]={};for(int i=0;i<84;i++){int v[3]={s[i],s[i]+mat[i][p0],s[i]+dot(i,u)};
  for(int j=0;j<3;j++){if(v[j]<0)abort();if(v[j]>0)f[j]|=(Mask)1<<i;if(v[j]>1)h[j]|=(Mask)1<<i;}}
 for(auto&m:moves)for(int j=0;j<3;j++)if(!(m.a&~f[j])&&!(m.b&~h[j])){
  V z{};for(int k=0;k<21;k++)z[k]=(j==1?e[k]:j==2?u[k]:0)+m.sg*((m.m>>k)&1);
  if(!fourth(z))continue;
  for(int i=0;i<84;i++)if(s[i]+dot(i,z)<0)abort();return true;
 }return false;
}
long long dfs(const S&s,V l,V h){
 if(++nodes>cap)return -1;
 bool change=true;while(change){change=false;for(int i=0;i<84;i++){int mx=s[i];
  for(int k=0;k<nr[i];k++){int j=idx[i][k];mx+=coef[i][k]>0?h[j]:-l[j];}if(mx<0)return 0;
  for(int k=0;k<nr[i];k++){int j=idx[i][k];if(coef[i][k]>0){int t=h[j]-mx;
   if(l[j]<t){l[j]=t;change=true;}}else{int t=l[j]+mx;if(h[j]>t){h[j]=t;change=true;}}}
 }}
 int at=-1;for(int j=0;j<21;j++)if(l[j]<h[j]&&(at<0||h[j]-l[j]<h[at]-l[at]))at=j;
 if(at<0){for(int i=0;i<84;i++)if(s[i]+dot(i,l)<0)abort();return mode?1:fourth(l);}
 long long sum=0;int a=l[at],b=h[at];for(int k=a;k<=b;k++){l[at]=h[at]=k;
  long long t=dfs(s,l,h);if(t<0||(!mode&&t))return t;sum+=t;}return sum;
}
long long solve(const S&s,int budget,int how){
 V l,h;int n=20*(*max_element(s.begin(),s.end()));l.fill(-n);h.fill(n);
 cap=budget;mode=how;nodes=0;return dfs(s,l,h);
}
extern "C" long long count(const int*raw,int cap){S s;copy(raw,raw+84,s.begin());return solve(s,cap,1);}
int test(const S&s){if(cheap(s))return 1;return (int)solve(s,30000,0);}
bool split(const S&s,int depth){
 E best{};int mx=0;
 for(E a:eqs){int v=s[a[2]]+s[a[3]]-s[a[0]]-s[a[1]];if(v>mx){mx=v;best=a;}}
 if(!mx){stat[6]++;if(balanced.size()<15000){balanced.push_back(s);labels.push_back({p0,mask0,sign0,t0});}return false;}
 if(!depth)return false;
 // Try several legally exhaustive splits. Both positive children have
 // a verified fourth point, which persists at every actual enlargement.
 int bestscore=-1,attempt=0,ra=0,rb=0;S a{},b{};
 for(E q:eqs)if(s[q[2]]+s[q[3]]-s[q[0]]-s[q[1]]==mx){
  S x=s,y=s;x[q[0]]+=(mx+1)/2;y[q[1]]+=mx/2+1;
  int i=test(x),j=test(y),sc=(i>0)+(j>0);
  if(sc==2)return true;
  if(sc>bestscore){bestscore=sc;a=x;b=y;ra=i;rb=j;}
  if(++attempt==3)break;
 }
 return (ra>0||(ra==0&&split(a,depth-1)))&&(rb>0||(rb==0&&split(b,depth-1)));
}
extern "C" void batch(int p,const int*ms,const int*weights,int n,long long*out){
 fill(stat,stat+9,0);p0=p;e.fill(0);e[p]=1;
 for(int k=0;k<n;k++){int mask=ms[k];int wt=weights[k];mask0=mask;
  for(int sg:{-1,1}){sign0=sg;
   for(int j=0,b=0;j<21;j++)u[j]=j==p?0:sg*((mask>>(b++))&1);
   S f;int minP=99,maxP=-99,minN=99,maxN=-99;
   for(int i=0;i<84;i++){f[i]=dot(i,u);
    if(mat[i][p]==1){minP=min(minP,f[i]);maxP=max(maxP,f[i]);}
    if(mat[i][p]==-1){minN=min(minN,f[i]);maxN=max(maxN,f[i]);}}
   // At the least slacks, both designated projected slices must have
   // exactly their required integer lifts: [0,1] and [t,t].
   int lower=max(-maxP,1+minN),upper=min(1+maxN,-minP);
   stat[0]+=wt;if(lower<=upper)stat[1]+=wt;
   for(int t=lower;t<=upper;t++){u[p]=t;t0=t;S s;
    for(int i=0;i<84;i++)s[i]=max({0,-mat[i][p],-f[i]-t*mat[i][p]});
    stat[2]+=wt;
    if(cheap(s)){stat[3]+=wt;continue;}
    int r=(int)solve(s,150000,0);
    if(r>0){stat[4]+=wt;continue;}
    if(r==0&&split(s,3)){stat[5]+=wt;continue;}
    stat[7]+=wt;if(r<0)stat[8]+=wt;
    pending.push_back({p,mask,sg,t});
   }
  }
 }
 copy(stat,stat+9,out);
}
extern "C" int get(int k,int*out){
 if(k==0){if(out)for(size_t i=0;i<pending.size();i++)copy(pending[i].begin(),pending[i].end(),out+4*i);return pending.size();}
 if(k==1){if(out)for(size_t i=0;i<labels.size();i++)copy(labels[i].begin(),labels[i].end(),out+4*i);return labels.size();}
 if(out)for(size_t i=0;i<balanced.size();i++)copy(balanced[i].begin(),balanced[i].end(),out+84*i);
 return balanced.size();
}
'''
adj=[set() for _ in I]
for k,(i,j) in enumerate(co):
    for l,(v,w) in enumerate(co):
        if (v-i,w-j) in {(0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)}:adj[k].add(l)
patch={(i,) for i in range(21)};codes=[]
for size in range(1,4):
    for q in sorted(patch):
        m=sum(1<<j for j in q);codes.extend((m,-m))
    if size<3:patch={tuple(sorted((*q,j))) for q in patch for i in q for j in adj[i] if j not in q}
codes=np.array(codes,np.int32)
tmp=tempfile.TemporaryDirectory();root=pathlib.Path(tmp.name);(root/"x.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",
                str(root/"x.cpp"),"-o",str(root/"x.so")],check=True)
lib=C.CDLL(str(root/"x.so"));ci=C.c_int
ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS");p64=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
def sig(n,args,res):
    f=getattr(lib,n);f.argtypes=args;f.restype=res;return f
sig("setup",[ptr,ptr,ci,ptr,ci],None)(D,EQ,len(EQ),codes,len(codes))
batch=sig("batch",[ci,ptr,ptr,ci,p64],None)
count=sig("count",[ptr,ci],C.c_longlong)
get=sig("get",[ci,C.c_void_p],ci)
def retrieve(k,n):
    x=np.empty((get(k,None),n),np.int32);get(k,x.ctypes.data);return x
masks=np.arange(1,1<<20,dtype=np.int32)
classes={}
for p in reps:
    other=[j for j in range(21) if j!=p];best=masks.copy()
    for g in sym:
        if g[p]!=p:continue
        small=np.arange(1024,dtype=np.int32);perm=[other.index(g[j]) for j in other]
        l=sum(((small>>i)&1)<<perm[i] for i in range(10))
        h=sum(((small>>i)&1)<<perm[i+10] for i in range(10))
        np.minimum(best,l[masks&1023]+h[masks>>10],out=best)
    ms,wt=np.unique(best,return_counts=True)
    wt=(len({g[p] for g in sym})*wt).astype(np.int32)
    classes[p]=(ms,wt)
print("unit pivot representatives",[(co[p],len(classes[p][0])) for p in reps],
      "signed labeled projected directions",21*2*len(masks),flush=True)
stats=np.zeros(9,np.int64);shards=0
for shard in range(48):
    if time.monotonic()-T>228:break
    for p in reps:
        ms,wt=classes[p];x=np.ascontiguousarray(ms[shard::48]);y=np.ascontiguousarray(wt[shard::48])
        ans=np.empty(9,np.int64);batch(p,x,y,len(x),ans);stats+=ans
    shards+=1
    if shards in (1,12,24,36,48):
        print("shards",shards,"labeled counters",stats.tolist(),"seconds",round(time.monotonic()-T,2),flush=True)
pending=retrieve(0,4);labs=retrieve(1,4);ss=retrieve(2,84)
print("coverage (directions, directions with a lift, lifts, patch fourth, exact DFS fourth,"
      " balance-excluded, balanced visits unweighted, unresolved lifts, root node limits)",stats.tolist(),
      "shards",shards,"of 48","unresolved orbit records",len(pending),
      "SHA256 sorted little-endian (p,compressed mask,sign,t)",
      hashlib.sha256(np.asarray(sorted(map(tuple,pending)),dtype="<i4").tobytes()).hexdigest(),
      "stored balanced leaves",len(labs),flush=True)

def integer(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([a.numerator*(t//a.denominator) for a in f],dtype=object)
def dimension(A):
    if not len(A):return 21
    m=len(A);z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
                        b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
    assert z.success
    q=integer(-z.ineqlin.marginals);dy=A.astype(object)@integer(z.x[:21])
    assert min(q)>=0 and min(dy)>=0 and not np.any(A.T.astype(object)@q) and np.all((dy>0)==(q==0))
    return 21-sp.Matrix(A[q>0].tolist()).rank()
hist=Counter();seen=set();cache={};hit=False
for lab,s in zip(labs,ss):
    if time.monotonic()-T>278:break
    p,mask,sg,t=map(int,lab)
    off=np.zeros(21,np.int32);off[np.arange(21)!=p]=sg*((mask>>np.arange(20))&1);off[p]=t
    if s.tobytes() in seen:continue
    seen.add(s.tobytes())
    assert np.all(Q@s==0) and count(s,2000000)==3
    h=np.r_[np.zeros(3,np.int64),inv@s[piv]];assert np.array_equal(R@h,s)
    e=np.eye(21,dtype=np.int32)[p];base=s+np.array([np.zeros(21,np.int32),e,off])@D.T
    assert min(base.ravel())>=0
    tight=np.all(base==0,axis=0);key=tight.tobytes()
    if key not in cache:cache[key]=dimension(D[tight])
    d=cache[key];hist[int(d)]+=1
    if d<3:continue
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    a=edge([(0,j) for j in range(9)]);b=edge([(i,8) for i in range(9)]);c=edge([(j,j) for j in range(9)])
    x=max(0,-min(a));y=max(0,-min(b),-min(c)-x)
    bd=tuple(tuple(v+k for v in t) for t,k in [(a,x),(b,y),(c,x+y)])
    print("TRIGGERED boundary",bd,"normalized hive",h.tolist(),"base offsets 0,e_p,v",p,off.tolist(),
          "exact dimension",d,flush=True)
    laws={0,1}
    for m in range(2,22):
        n=count(m*s,100000000)
        print("stretch",m,"exact" if n>=0 else "node limit",n,flush=True)
        if n<0:break
        pred=[2*m+1,math.comb(m+2,2)];laws={i for i in laws if n==pred[i]}
        if not laws:break
    hit=True;break
print("distinct realizable base-three leaves checked by dimension",dict(hist),"candidate",hit,
      "first unresolved records",pending[:15].tolist(),"seconds",round(time.monotonic()-T,2))
tmp.cleanup()
```
