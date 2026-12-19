```python
import ctypes as C
import hashlib, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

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
for j,(a,b,c,d) in enumerate(EQ):Q[j,[a,b,c,d]]=[-1,-1,1,1]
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

# Keep all internal C++ names private. In particular do not export a
# data symbol named "stat", which can resolve to libc's function.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <vector>
namespace {
using namespace std;
using V=array<int,21>;using S=array<int,84>;using E=array<int,4>;using Bits=unsigned __int128;
int nr[84]{},ix[84][4]{},cf[84][4]{},D[84][21]{};
vector<E> eqs,remaining,labels;vector<S> balanced;
struct Move{int mask,sg;Bits a=0,b=0;};vector<Move> moves;
int p,mask0,sg0,t0,nodes,limit;V e{},u{};bool counting;
inline int dot(int i,const V&v){int z=0;for(int k=0;k<nr[i];k++)z+=cf[i][k]*v[ix[i][k]];return z;}
bool fourth(const V&z){if(z==e||z==u)return false;for(int a:z)if(a)return true;return false;}
void verify(const V&z,const S&s){
 if(!fourth(z))abort();for(int i=0;i<84;i++)if(s[i]+dot(i,z)<0)abort();
}
bool patch(const S&s){
 Bits f[3]{},h[3]{};
 for(int i=0;i<84;i++){int v[3]={s[i],s[i]+D[i][p],s[i]+dot(i,u)};
  for(int j=0;j<3;j++){if(v[j]<0)abort();if(v[j]>0)f[j]|=(Bits)1<<i;if(v[j]>1)h[j]|=(Bits)1<<i;}}
 for(const auto&m:moves)for(int j=0;j<3;j++)if(!(m.a&~f[j])&&!(m.b&~h[j])){
  V z{};for(int k=0;k<21;k++)z[k]=(j==1?e[k]:j==2?u[k]:0)+m.sg*((m.mask>>k)&1);
  if(fourth(z)){verify(z,s);return true;}
 }return false;
}
long long dfs(const S&s,V l,V h){
 if(++nodes>limit)return -1;
 bool change=true;while(change){change=false;for(int i=0;i<84;i++){int a=s[i];
  for(int k=0;k<nr[i];k++){int j=ix[i][k];a+=(cf[i][k]>0?h[j]:-l[j]);}
  if(a<0)return 0;
  for(int k=0;k<nr[i];k++){int j=ix[i][k];if(cf[i][k]>0){int t=h[j]-a;
   if(t>l[j]){l[j]=t;change=true;}}else{int t=l[j]+a;if(t<h[j]){h[j]=t;change=true;}}}
 }}
 int at=-1;
 for(int j=0;j<21;j++)if(l[j]<h[j]&&(at<0||h[j]-l[j]<h[at]-l[at]))at=j;
 if(at<0){for(int i=0;i<84;i++)if(s[i]+dot(i,l)<0)abort();
  if(counting)return 1;if(!fourth(l))return 0;verify(l,s);return 1;}
 int lo=l[at],hi=h[at];long long sum=0;
 for(int k=lo;k<=hi;k++){l[at]=h[at]=k;long long t=dfs(s,l,h);
  if(t<0||(!counting&&t))return t;sum+=t;}return sum;
}
long long solve(const S&s,int budget,bool all=false){
 V l,h;int n=20*(*max_element(s.begin(),s.end()));l.fill(-n);h.fill(n);
 limit=budget;nodes=0;counting=all;return dfs(s,l,h);
}
void setshape(int pivot,int mask,int sg,int t){
 p=pivot;mask0=mask;sg0=sg;t0=t;e.fill(0);e[p]=1;
 for(int j=0,b=0;j<21;j++)if(j==p)u[j]=t;else u[j]=sg*((mask>>(b++))&1);
}
S minimum(){S s;for(int i=0;i<84;i++)s[i]=max({0,-D[i][p],-dot(i,u)});return s;}
int oracle(const S&s){if(patch(s))return 1;return (int)solve(s,80000);}
int balanced_visits=0;
bool split(const S&s,int depth){
 int mx=0;for(E q:eqs)mx=max(mx,s[q[2]]+s[q[3]]-s[q[0]]-s[q[1]]);
 if(!mx){balanced_visits++;if(labels.size()<30000){labels.push_back({p,mask0,sg0,t0});balanced.push_back(s);}return false;}
 if(!depth)return false;
 int score=-1,ia=0,ib=0,tried=0;S a,b;
 for(E q:eqs)if(s[q[2]]+s[q[3]]-s[q[0]]-s[q[1]]==mx){
  S x=s,y=s;x[q[0]]+=(mx+1)/2;y[q[1]]+=mx/2+1;
  int i=oracle(x),j=oracle(y),v=(i>0)+(j>0);
  if(v==2)return true;
  if(v>score){a=x;b=y;ia=i;ib=j;score=v;}
  if(++tried==4)break;
 }
 return (ia>0||(ia==0&&split(a,depth-1)))&&(ib>0||(ib==0&&split(b,depth-1)));
}
}
#define API extern "C" __attribute__((visibility("default")))
API void ktt_init(const int*mat,const int*eq,int ne,const int*codes,int nm){
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)if((D[i][j]=mat[21*i+j])){
  int k=nr[i]++;if(k>=4)abort();ix[i][k]=j;cf[i][k]=D[i][j];}
 for(int i=0;i<ne;i++){E a;std::copy(eq+4*i,eq+4*i+4,a.begin());eqs.push_back(a);}
 for(int i=0;i<nm;i++){Move m{};m.mask=abs(codes[i]);m.sg=codes[i]>0?1:-1;V v{};
  for(int j=0;j<21;j++)v[j]=m.sg*((m.mask>>j)&1);
  for(int j=0;j<84;j++){int t=-dot(j,v);if(t>0)m.a|=(Bits)1<<j;if(t>1)m.b|=(Bits)1<<j;if(t>2)abort();}
  moves.push_back(m);}
}
API void ktt_screen(int pivot,const int*ms,const int*wt,int n,long long*out){
 std::fill(out,out+7,0);
 for(int k=0;k<n;k++)for(int sg:{-1,1}){
  setshape(pivot,ms[k],sg,0);
  int minP=99,maxP=-99,minN=99,maxN=-99;S f;
  for(int i=0;i<84;i++){f[i]=dot(i,u);
   if(D[i][p]==1){minP=std::min(minP,f[i]);maxP=std::max(maxP,f[i]);}
   if(D[i][p]==-1){minN=std::min(minN,f[i]);maxN=std::max(maxN,f[i]);}}
  int lower=std::max(-maxP,1+minN),upper=std::min(1+maxN,-minP);
  int w=wt[k];out[0]+=w;if(lower<=upper)out[1]+=w;
  for(int t=lower;t<=upper;t++){t0=t;u[p]=t;S s;
   for(int i=0;i<84;i++)s[i]=std::max({0,-D[i][p],-f[i]-t*D[i][p]});
   out[2]+=w;if(patch(s)){out[3]+=w;continue;}
   int r=(int)solve(s,150000);
   if(r>0){out[4]+=w;continue;}
   if(r<0)out[6]+=w;else out[5]+=w;
   remaining.push_back({p,ms[k],sg,t});
  }
 }
}
API int ktt_split(const int*lab,int dep){
 setshape(lab[0],lab[1],lab[2],lab[3]);S s=minimum();
 int r=oracle(s);if(r!=0)return r;return split(s,dep)?1:0;
}
API long long ktt_count(const int*raw,int cap){S s;std::copy(raw,raw+84,s.begin());return solve(s,cap,true);}
API int ktt_get(int k,int*out){
 if(k==0){if(out)for(size_t i=0;i<remaining.size();i++)std::copy(remaining[i].begin(),remaining[i].end(),out+4*i);
  return remaining.size();}
 if(k==1){if(out)for(size_t i=0;i<labels.size();i++)std::copy(labels[i].begin(),labels[i].end(),out+4*i);
  return labels.size();}
 if(out)for(size_t i=0;i<balanced.size();i++)std::copy(balanced[i].begin(),balanced[i].end(),out+84*i);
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
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fvisibility=hidden","-shared","-fPIC",
                str(root/"x.cpp"),"-o",str(root/"x.so")],check=True)
lib=C.CDLL(str(root/"x.so"));ci=C.c_int
ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS");p64=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
def sig(n,args,res):
    f=getattr(lib,"ktt_"+n);f.argtypes=args;f.restype=res;return f
sig("init",[ptr,ptr,ci,ptr,ci],None)(D,EQ,len(EQ),codes,len(codes))
screen=sig("screen",[ci,ptr,ptr,ci,p64],None)
split=sig("split",[ptr,ci],ci)
count=sig("count",[ptr,ci],C.c_longlong)
get=sig("get",[ci,C.c_void_p],ci)
def retrieve(k,n):
    x=np.empty((get(k,None),n),np.int32);get(k,x.ctypes.data);return x
masks=np.arange(1,1<<20,dtype=np.int32);classes={}
for p in reps:
    other=[j for j in range(21) if j!=p];best=masks.copy()
    for g in sym:
        if g[p]!=p:continue
        small=np.arange(1024,dtype=np.int32);perm=[other.index(g[j]) for j in other]
        l=sum(((small>>i)&1)<<perm[i] for i in range(10))
        h=sum(((small>>i)&1)<<perm[i+10] for i in range(10))
        np.minimum(best,l[masks&1023]+h[masks>>10],out=best)
    ms,wt=np.unique(best,return_counts=True)
    wt=(len({g[p] for g in sym})*wt).astype(np.int32);classes[p]=(ms,wt)
# Independently audit the slice test: on the first projected mask the
# exhaustive search of all potentially tight lifts agrees with the formula.
for p in reps:
    for sg in (-1,1):
        v=np.zeros(21,np.int32);v[next(i for i in range(21) if i!=p)]=sg
        g=D[:,p];f=D@v
        lo=max(-max(f[g==1]),1+min(f[g==-1]));hi=min(1+max(f[g==-1]),-min(f[g==1]))
        for t in range(-6,7):
            s=np.maximum.reduce([np.zeros(84,np.int32),-g,-f-t*g])
            lifts=lambda b:(-min(b[g==1]),min(b[g==-1]))
            assert (lo<=t<=hi)==(lifts(s)==(0,1) and lifts(s+f)==(t,t))
print("unit pivot representatives",[(co[p],len(classes[p][0])) for p in reps],
      "signed labeled projected directions",21*2*len(masks),flush=True)

stats=np.zeros(7,np.int64);shards=0
for shard in range(48):
    if time.monotonic()-T>205:break
    for p in reps:
        ms,wt=classes[p];x=np.ascontiguousarray(ms[shard::48]);y=np.ascontiguousarray(wt[shard::48])
        ans=np.empty(7,np.int64);screen(p,x,y,len(x),ans);stats+=ans
    shards+=1
    if shards in (1,12,24,36,48):
        print("shards",shards,"counts",stats.tolist(),"seconds",round(time.monotonic()-T,2),flush=True)
pending=retrieve(0,4)
def digest(a):return hashlib.sha256(np.asarray(sorted(map(tuple,a)),dtype="<i4").tobytes()).hexdigest()
print("formal outcomes (projected directions, nonempty lift ranges, lifts, patch fourth,"
      " DFS fourth, exactly three, node cap)",stats.tolist(),"shards",shards,"of 48",
      "retained orbit records",len(pending),"SHA256",digest(pending),flush=True)
def weight(lab):
    p,m,sg,t=lab;ms,wt=classes[int(p)];j=np.searchsorted(ms,m);assert ms[j]==m;return int(wt[j])
assert stats[2]==sum(stats[3:]) and sum(weight(l) for l in pending)==stats[5]+stats[6]
rng=np.random.default_rng(7633)
closed=set();splitstats=Counter()
for j in rng.permutation(len(pending)):
    if time.monotonic()-T>248:break
    r=split(pending[j],5);splitstats["tested"]+=1
    if r>0:closed.add(int(j));splitstats["labeled excluded"]+=weight(pending[j])
    if r<0:splitstats["node cap"]+=1
print("additional cutoff-free balance exclusions",len(closed),dict(splitstats),flush=True)
labs=retrieve(1,4);ss=retrieve(2,84)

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
    if time.monotonic()-T>280:break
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
    if d==2:
        # A relative-interior integral anchor would admit both +/-e_p:
        # each nonconstant strict row has integral slack at least one.
        # This would make the only three hives collinear.
        assert not any(np.all(row>=np.abs(D[:,p])) for row in base)
        continue
    assert d>=3
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    a=edge([(0,j) for j in range(9)]);b=edge([(i,8) for i in range(9)]);c=edge([(j,j) for j in range(9)])
    x=max(0,-min(a));y=max(0,-min(b),-min(c)-x)
    bd=tuple(tuple(v+k for v in part) for part,k in [(a,x),(b,y),(c,x+y)])
    assert all(min(part)>=0 and all(i>=j for i,j in zip(part,part[1:])) for part in bd)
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
rest=[x for j,x in enumerate(pending) if j not in closed]
print("outstanding screened orbit records",len(rest),"SHA256",digest(rest),"first",np.asarray(rest[:12]).tolist(),
      "balanced three-point supports audited by dimension",dict(hist),"candidate",hit,
      "seconds",round(time.monotonic()-T,2),flush=True)
tmp.cleanup()
```
