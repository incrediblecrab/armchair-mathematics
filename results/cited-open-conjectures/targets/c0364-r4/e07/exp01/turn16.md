```python
import ctypes as C, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

# Search all three-arm spread patterns, not just fibers having a unit
# edge, collinear fibers, or sums of column-Pieri hives. Normalize the
# three SL(8) weights to last part zero. Their common determinant shifts
# are unrestricted. A permutation or simultaneous dual preserves H(M)
# at every M, hence also the dimension/relative-interior trigger.
T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
R=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        vs=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in vs):
            r=np.zeros(45,np.int32)
            for v,t in zip(vs,(-1,1,1,-1)):r[vi[v]]=t
            R.append(r)
R=np.array(R);D=np.ascontiguousarray(R[:,I])
weights=sorted([tuple(reversed(t))+(0,) for t in itertools.combinations_with_replacement(range(7),7)],
               key=lambda a:(a[0],a))
index={a:i for i,a in enumerate(weights)}
dual=np.array([index[tuple(a[0]-x for x in a[::-1])] for a in weights],np.int32)
assert all(dual[dual[i]]==i for i in range(len(dual)))
W=np.array(weights,np.int32)
cpp=r'''
#include <algorithm>
#include <array>
#include <cstring>
#include <vector>
namespace {
using namespace std;
using P=array<int,8>;using V=array<int,21>;using H=array<int,45>;using S=array<int,84>;
vector<P> parts;vector<int> du,sz;
int internal[21],nr[84],idx[84][4],cf[84][4],br[84][4],bc[84][4],nb[84];
int f(int i,int j){return j*(j+1)/2+i;}
int eval(int i,const V&v){int z=0;for(int u=0;u<nr[i];u++)z+=cf[i][u]*v[idx[i][u]];return z;}
bool tighten(const S&s,V&lo,V&hi,const bool*tight=nullptr){
 bool changed=true;
 while(changed){changed=false;for(int i=0;i<84;i++){
  if(tight&&!tight[i])continue;int mx=s[i];
  for(int u=0;u<nr[i];u++){int j=idx[i][u];mx+=cf[i][u]>0?hi[j]:-lo[j];}
  if(mx<0)return false;
  for(int u=0;u<nr[i];u++){int j=idx[i][u];
   if(cf[i][u]>0){int k=hi[j]-mx;if(lo[j]<k){lo[j]=k;changed=true;}}
   else{int k=lo[j]+mx;if(hi[j]>k){hi[j]=k;changed=true;}}}
 }}return true;
}
int nodes,cap,stop,count0;bool timeout0;V solutions[4];
void dfs(const S&s,V l,V h){
 if(++nodes>cap){timeout0=true;return;}
 if(!tighten(s,l,h))return;
 int at=-1;
 for(int j=0;j<21;j++)if(l[j]<h[j]&&(at<0||h[j]-l[j]<h[at]-l[at]))at=j;
 if(at<0){if(count0<4)solutions[count0]=l;count0++;return;}
 int l0=l[at],h0=h[at];for(int k=l0;k<=h0;k++){
  l[at]=h[at]=k;dfs(s,l,h);if(timeout0||count0>=stop)return;}
}
int fiber(const P&a,const P&b,const P&c,int m,H&bd,S&s,int limit,int budget){
 // Here a,b,c are invariant weights. Row r of nu is K-c[7-r].
 int K=0;for(int i=0;i<8;i++)K+=a[i]+b[i]+c[i];if(K%8)return 0;K/=8;
 for(int i=0;i<8;i++)for(int j=0;j<8;j++){
  if(i+j<8&&a[i]+b[j]<K-c[7-i-j])return 0;
  if(i+j>=7&&a[i]+b[j]>K-c[14-i-j])return 0;}
 int L[9]{},N[9]{},B[9]{};
 for(int j=1;j<=8;j++){L[j]=L[j-1]+m*a[j-1];N[j]=N[j-1]+m*(K-c[8-j]);
  B[j]=B[j-1]+m*b[j-1];}
 if(N[8]!=L[8]+B[8])abort();
 bd.fill(0);for(int j=0;j<=8;j++){bd[f(0,j)]=L[j];bd[f(j,j)]=N[j];bd[f(j,8)]=L[8]+B[j];}
 V lo,hi;
 // Horizontal differences g_t^j interlace with the bottom edge:
 // b_t >= g_t^j >= b_{8-j+t}. Use both ends of each row.
 for(int j=2,k=0;j<8;j++)for(int i=1;i<j;i++,k++){
  lo[k]=max(L[j]+B[8-j+i]-B[8-j],N[j]-(B[j]-B[i]));
  hi[k]=min(L[j]+B[i],N[j]-(B[8]-B[8-j+i]));
  if(lo[k]>hi[k])return 0;}
 for(int i=0;i<84;i++){int t=0;for(int u=0;u<nb[i];u++)t+=bc[i][u]*bd[br[i][u]];s[i]=t;}
 nodes=count0=0;cap=budget;stop=limit;timeout0=false;dfs(s,lo,hi);return timeout0?-1:count0;
}
struct Record{array<int,3> ids;int weight,kind;S s;V v[3];};
vector<Record> pending;long long totals[14];bool example[3];
void test(int a,int b,int c,int wt){
 H h;S s;int n=fiber(parts[a],parts[b],parts[c],1,h,s,4,2000000);
 totals[0]++;totals[1]+=wt;
 if(n<0){totals[12]+=wt;return;}
 totals[2+n]+=wt;
 if(n!=3)return;
 S base[3];bool tight[84];int p=-1,q=-1;V v,w;
 for(int j=0;j<21;j++){v[j]=solutions[1][j]-solutions[0][j];w[j]=solutions[2][j]-solutions[0][j];
  if(v[j]!=0)p=j;}
 if(p<0)abort();for(int j=0;j<21;j++)if(v[p]*w[j]!=w[p]*v[j]){q=j;break;}
 for(int i=0;i<84;i++){tight[i]=true;for(int k=0;k<3;k++){
  base[k][i]=s[i]+eval(i,solutions[k]);if(base[k][i]<0)abort();if(base[k][i])tight[i]=false;}}
 // Their barycenter is reversible along the affine hull of the three
 // points. Subtract those directions to kill p (and q). Interval
 // propagation uses exact real bounds, not an integral tangent test.
 V l,r;l.fill(-1);r.fill(1);l[p]=r[p]=0;if(q>=0)l[q]=r[q]=0;
 S zeros{};if(!tighten(zeros,l,r,tight))abort();
 bool rigid=true;for(int j=0;j<21;j++)if(l[j]||r[j])rigid=false;
 int kind=rigid?(q<0?1:2):0;
 if(kind==2){for(int k=0;k<3;k++){bool interior=true;
   for(int i=0;i<84;i++)if(!base[k][i]&&(eval(i,v)||eval(i,w)))interior=false;
   if(interior)kind=0;}}
 if(kind)totals[6+kind]+=wt;else totals[9]+=wt;
 if(!kind||!example[kind]){
  Record rec{{a,b,c},wt,kind,base[0],{}};
  for(int k=0;k<3;k++)for(int j=0;j<21;j++)rec.v[k][j]=solutions[k][j]-solutions[0][j];
  pending.push_back(rec);example[kind]=true;}
}
}
#define API extern "C" __attribute__((visibility("default")))
API void ktt_init(const int*rr,const int*ii,const int*pp,const int*dd,int n){
 int reverse[45];std::fill(reverse,reverse+45,-1);
 for(int j=0;j<21;j++)reverse[ii[j]]=j;
 for(int i=0;i<84;i++)for(int j=0;j<45;j++)if(rr[i*45+j]){
  int k=reverse[j];if(k<0){int t=nb[i]++;br[i][t]=j;bc[i][t]=rr[i*45+j];}
  else{int t=nr[i]++;idx[i][t]=k;cf[i][t]=rr[i*45+j];}}
 for(int i=0;i<n;i++){P a;int s=0;for(int j=0;j<8;j++)s+=(a[j]=pp[8*i+j]);
  parts.push_back(a);du.push_back(dd[i]);sz.push_back(s);}
}
API void ktt_shard(int shell,int shard,long long*out){
 std::fill(totals,totals+14,0);std::fill(example,example+3,false);pending.clear();
 int n=0;while(n<(int)parts.size()&&parts[n][0]<=shell)n++;
 int first=0;while(first<n&&parts[first][0]<shell)first++;
 for(int a=shard;a<n;a+=48)for(int b=a;b<n;b++)for(int c=std::max(b,first);c<n;c++){
  if((sz[a]+sz[b]+sz[c])%8)continue;
  std::array<int,3> t{a,b,c},d{du[a],du[b],du[c]};std::sort(d.begin(),d.end());
  if(d<t)continue;
  int wt=(a==c?1:a==b||b==c?3:6)*(t==d?1:2);test(a,b,c,wt);}
 std::copy(totals,totals+14,out);
}
API int ktt_copy(int*out){
 if(out)for(const auto&r:pending){for(int x:r.ids)*out++=x;*out++=r.weight;*out++=r.kind;
  for(int x:r.s)*out++=x;for(auto u:r.v)for(int x:u)*out++=x;}
 return pending.size();
}
API int ktt_one(const int*id,int m,int stop,int*h0,int*pts){
 H h;S s;int n=fiber(parts[id[0]],parts[id[1]],parts[id[2]],m,h,s,stop,90000000);
 if(n>0){for(int k=0;k<std::min(n,4);k++)for(int j=0;j<21;j++)pts[21*k+j]=solutions[k][j];
  std::copy(h.begin(),h.end(),h0);}
 return n;
}
'''
def rank(A):
    return DomainMatrix.from_list(A.tolist(),ZZ).rank() if len(A) else 0
def integer(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([a.numerator*(t//a.denominator) for a in f],dtype=object)
cache={}
def dimension(t):
    k=np.packbits(t).tobytes()
    if k not in cache:
        A=D[t];m=len(A)
        if not m:cache[k]=21
        else:
            z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
                      b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
            assert z.success
            q=integer(-z.ineqlin.marginals);v=A.astype(object)@integer(z.x[:21])
            assert min(q)>=0 and min(v)>=0 and not np.any(A.T.astype(object)@q) and np.all((q==0)==(v>0))
            cache[k]=21-rank(A[q>0])
    return cache[k]

with tempfile.TemporaryDirectory() as td:
    root=pathlib.Path(td);(root/"h.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fvisibility=hidden",
                    "-shared","-fPIC",str(root/"h.cpp"),"-o",str(root/"h.so")],check=True)
    lib=C.CDLL(str(root/"h.so"));ci=C.c_int;ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    p64=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
    def sig(n,args,res):
        f=getattr(lib,"ktt_"+n);f.argtypes=args;f.restype=res;return f
    sig("init",[ptr,ptr,ptr,ptr,ci],None)(R,np.array(I,np.int32),W,dual,len(W))
    shard=sig("shard",[ci,ci,p64],None)
    copy=sig("copy",[C.c_void_p],ci)
    one=sig("one",[ptr,ci,ci,ptr,ptr],ci)
    def boundary(ids):
        a,b,c=W[ids];total=int(a.sum()+b.sum()+c.sum())
        assert total%8==0
        return tuple(tuple(map(int,p)) for p in (a,b,total//8-c[::-1]))
    def replay(ids,label):
        h=np.empty(45,np.int32);pts=np.empty((4,21),np.int32);bd=boundary(ids)
        n=one(ids,1,4,h,pts);assert n==3
        h[I]=pts[0];s=R@h;u=pts[:3]-pts[0]
        assert min(s)>=0 and np.all(s+u@D.T>=0)
        print(label,"boundary",bd,"full hive",h.tolist(),"base offsets",u.tolist(),flush=True)
        return h,pts
    # A known coefficient-three boundary audits ordering, the gauge and
    # the full enumerator independently of symmetry-orbit weighting.
    a=(2,2,1,1,0,0,0,0);nu=(3,3,2,2,1,1,0,0)
    ids=np.array([index[a],index[a],index[tuple(nu[0]-x for x in nu[::-1])]],np.int32)
    assert boundary(ids)==(a,a,nu)
    h=np.empty(45,np.int32);pts=np.empty((4,21),np.int32)
    assert [one(ids,m,1000,h,pts) for m in (1,2,3)]==[3,6,10]
    aggregate=np.zeros(14,np.int64);histall=Counter();examples={};hit=False
    for shell in range(7):
        total=np.zeros(14,np.int64);hist=Counter();finished=0
        for sh in range(48):
            if time.monotonic()-T>266:break
            ans=np.zeros(14,np.int64);shard(shell,sh,ans);total+=ans
            arr=np.empty((copy(None),5+84+63),np.int32);copy(arr.ctypes.data)
            for row in arr:
                ids=row[:3];wt,kind=map(int,row[3:5]);s=row[5:89];u=row[89:].reshape(3,21)
                if kind:
                    examples[shell,kind]=ids.copy()
                    continue
                base=s+u@D.T;assert min(base.ravel())>=0
                d=dimension(np.all(base==0,axis=0))
                col=not np.any(np.outer(u[1],u[2])!=np.outer(u[2],u[1]))
                if d==2:
                    if col:interior=any(21-rank(D[r==0])==2 for r in base)
                    else:interior=any(not np.any((u@D[r==0].T)) for r in base)
                else:interior=False
                hist[d,col,interior]+=wt;examples[shell,d]=ids.copy()
                if d<3 and not interior:continue
                h,pts=replay(ids,"TRIGGERED")
                print("dimension",d,"interior",interior,flush=True)
                laws={0,1}
                for m in range(2,22):
                    pred=[2*m+1,math.comb(m+2,2)]
                    n=one(ids,m,max(pred)+1,h,pts)
                    print("scale",m,"exact" if 0<=n<=max(pred) else "node limit" if n<0 else "at least",n,flush=True)
                    if n<0:break
                    laws={i for i in laws if n==pred[i]}
                    if not laws:break
                hit=True;break
            finished+=1
            if hit:break
        hist[1,True,False]+=int(total[7]);hist[2,False,False]+=int(total[8])
        assert hit or sum(hist.values())==total[5]
        if finished==48:
            # Independent total of ordered, determinant-compatible triples.
            def totalordered(K):
                h=np.bincount(W[W[:,0]<=K].sum(1)%8,minlength=8)
                return sum(int(h[i])*int(h[j])*int(h[(-i-j)%8]) for i in range(8) for j in range(8))
            assert total[1]==totalordered(shell)-totalordered(shell-1)
        aggregate+=total;histall+=hist
        print("max spread exactly",shell,"shards",finished,"of 48; orbits",int(total[0]),
              "ordered compatible",int(total[1]),"coefficient 0,1,2,3,>=4",total[2:7].tolist(),
              "node limits",int(total[12]),"base-three (d,collinear,interior)",dict(hist),
              "elapsed",round(time.monotonic()-T,2),flush=True)
        if hit or finished<48:break
    print("total orbits",int(aggregate[0]),"ordered",int(aggregate[1]),"fiber outcomes",aggregate[2:7].tolist(),
          "base-three geometry",dict(histall),"unresolved base counts",int(aggregate[12]),"candidate",hit,flush=True)
    if not hit:
        for d in (1,2):
            keys=[k for k in examples if k[1]==d]
            if not keys:continue
            ids=examples[max(keys)];h,pts=replay(ids,"noncounterexample")
            print("dimension",d,"exact H(1),H(2),H(3)",[one(ids,m,1000,h,pts) for m in (1,2,3)],flush=True)
```
