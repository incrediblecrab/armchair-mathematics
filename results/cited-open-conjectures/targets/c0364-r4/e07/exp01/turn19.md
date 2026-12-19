```python
import ctypes as C
import itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

T = time.monotonic()
V = [(i,j) for j in range(9) for i in range(j+1)]
vi = {v:k for k,v in enumerate(V)}
I = [k for k,(i,j) in enumerate(V) if 0<i<j<8]
R = []
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        vs = [(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in vs):
            r = np.zeros(45,np.int32)
            for v,t in zip(vs,(-1,1,1,-1)): r[vi[v]] = t
            R.append(r)
R = np.array(R)
D = np.ascontiguousarray(R[:,I])
inc = np.array([R@np.array([min(j,k) for i,j in V],np.int32) for k in range(1,8)])
assert np.all((inc==0)|(inc==1)) and inc.sum(0).max()==1
gr = np.where(inc.sum(0),inc.argmax(0),-1).astype(np.int32)

# Keep the three tableaux until the saturated prefix count reaches four.
# For a fixed row-length vector d, a three-tableau profile can be enlarged
# to a maximal one still having those same three tableaux. Test only maxima.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <unordered_map>
#include <vector>
namespace {
using namespace std;
using P=array<int,8>; using G=array<int,7>; using V=array<int,21>;
using H=array<int,45>; using S=array<int,84>; using Bits=unsigned __int128;
struct BH{size_t operator()(Bits a) const{
 return uint64_t(a)^(uint64_t(a>>64)*0x9e3779b97f4a7c15ull);}};
struct VH{size_t operator()(const V&a) const{size_t h=0;for(int x:a)h=h*239017+x;return h;}};
int f(int i,int j){return j*(j+1)/2+i;}
int ix[84][4],cf[84][4],ne[84],rv[84][4],rc[84][4],iv[21],gr[84];
int hv(int i,const H&v){int z=0;for(int k=0;k<4;k++)z+=rc[i][k]*v[rv[i][k]];return z;}
struct Col{int n=0,r[8]{};}; vector<Col> cols[8];
struct Tab{V v{};array<signed char,84>s{};G req{};};
int ht[4],width,x[8][8]{}; P dd{},mu{}; vector<Tab> tabs;
unordered_map<int,vector<int>> groups; vector<int> keys;
struct Bucket{int n=0,id[3]{};};
void append(Bucket&x,const Bucket&y){
 if(x.n==4||!y.n)return;
 if(x.n+y.n>=4){x.n=4;return;}
 for(int j=0;j<y.n;j++)x.id[x.n++]=y.id[j];
}
void gen(int k,const Col*prev){
 if(k==width){
  int key=0;for(int i=0;i<8;i++)key|=dd[i]<<(3*i);
  H h{};for(int j=1;j<=8;j++){int t=0;for(int i=1;i<=j;i++){t+=x[j-1][i-1];
    h[f(i,j)]=h[f(min(i,j-1),j-1)]+t;}}
  Tab t;for(int i=0;i<21;i++)t.v[i]=h[iv[i]];
  for(int i=0;i<84;i++){int a=hv(i,h);if(abs(a)>8)abort();t.s[i]=a;
   if(gr[i]>=0)t.req[gr[i]]=max(t.req[gr[i]],-a);else if(a<0)abort();}
  groups[key].push_back(tabs.size());tabs.push_back(t);return;
 }
 for(auto&c:cols[ht[k]]){bool ok=true;if(prev)for(int j=0;j<c.n;j++)if(prev->r[j]>c.r[j])ok=false;
  if(!ok)continue;for(int j=0;j<c.n;j++){dd[c.r[j]]++;x[c.r[j]][j]++;}
  gen(k+1,&c);for(int j=0;j<c.n;j++){dd[c.r[j]]--;x[c.r[j]][j]--;}}
}
unordered_map<Bits,int,BH> dims;
V neg(V a){for(int&x:a)x=-x;return a;}
bool norm(V&a){int g=0;for(int t:a)g=gcd(g,abs(t));if(!g)return false;
 if(g!=1)for(int&t:a)t/=g;return true;}
bool rigid(Bits tight,int p,int q){
 V l,h;l.fill(-1);h.fill(1);l[p]=h[p]=0;if(q>=0)l[q]=h[q]=0;
 bool change=true;while(change){change=false;for(int i=0;i<84;i++)if(tight>>i&1){
  int mx=0;for(int t=0;t<ne[i];t++)mx+=cf[i][t]>0?h[ix[i][t]]:-l[ix[i][t]];
  if(mx<0)abort();for(int t=0;t<ne[i];t++){int j=ix[i][t];
   if(cf[i][t]>0){int k=h[j]-mx;if(l[j]<k){l[j]=k;change=true;}}
   else{int k=l[j]+mx;if(h[j]>k){h[j]=k;change=true;}}}
 }}
 int nf=0;for(int j=0;j<21;j++)if(l[j]||h[j])nf++;
 if(!nf)return true;
 vector<V> a;for(int i=0;i<84;i++)if(tight>>i&1){V r{};for(int t=0;t<ne[i];t++){
   int j=ix[i][t];if(l[j]||h[j])r[j]=cf[i][t];}if(norm(r))a.push_back(r);}
 while(nf){
  unordered_map<V,int,VH> seen;vector<V>b;int eq=-1;
  for(V r:a){if(seen.count(r))continue;
   if(seen.count(neg(r)))eq=b.size();seen[r]=b.size();b.push_back(r);}
  if(eq<0){
   for(int i=0;i<(int)b.size()&&eq<0;i++)for(int j=0;j<i;j++){
    V s;for(int k=0;k<21;k++)s[k]=-b[i][k]-b[j][k];
    if(norm(s)&&seen.count(s)){eq=i;break;}
   }
  }
  if(eq<0)return false;
  // A positive dependence proves b[eq] vanishes throughout the cone.
  V e=b[eq];int j=-1;for(int i=0;i<21;i++)if(e[i]&&(j<0||abs(e[i])<abs(e[j])))j=i;
  if(e[j]<0)e=neg(e);
  a.clear();for(const V&r:b){V v;
   for(int i=0;i<21;i++){long long x=(long long)e[j]*r[i]-(long long)r[j]*e[i];
    if(x>1000000||x< -1000000)return false;v[i]=int(x);}if(norm(v))a.push_back(v);}
  nf--;
 }return true;
}
struct Rec{P la,mu,nu;S s;V u[3],anchor;int kind;};vector<Rec> pending;
bool sample[3];
void maximal(const Bucket&b,const G&g,const P&d,long long*out){
 Bits z[3]{};S s{};V u[3];for(int j=0;j<3;j++){auto&t=tabs[b.id[j]];u[j]=t.v;
  for(int i=0;i<84;i++){int a=t.s[i]+(gr[i]>=0?g[gr[i]]:0);
   if(a<0)abort();if(!a)z[j]|=(Bits)1<<i;if(!j)s[i]=a;}}
 V anchor=u[0];for(int j=0;j<3;j++)for(int k=0;k<21;k++)u[j][k]-=anchor[k];
 int p=-1,q=-1;for(int j=0;j<21;j++)if(u[1][j])p=j;if(p<0)abort();
 for(int j=0;j<21;j++)if(u[1][p]*u[2][j]!=u[1][j]*u[2][p]){q=j;break;}
 Bits tight=z[0]&z[1]&z[2];auto it=dims.find(tight);int d0=it==dims.end()?0:it->second;
 if(!d0&&rigid(tight,p,q)){d0=q<0?1:2;dims.emplace(tight,d0);}
 int kind=d0==1?1:(d0==2&&q>=0&&z[0]!=tight&&z[1]!=tight&&z[2]!=tight)?2:0;
 if(kind){out[5+kind]++;if(sample[kind])return;sample[kind]=true;}
 Rec t{};t.kind=kind;t.anchor=anchor;t.mu=mu;
 for(int j=6;j>=0;j--)t.la[j]=g[j]+t.la[j+1];
 for(int j=0;j<8;j++)t.nu[j]=t.la[j]+d[j];t.s=s;copy(u,u+3,t.u);pending.push_back(t);
}
void group(int key,long long*out){
 P d;for(int j=0;j<8;j++)d[j]=(key>>(3*j))&7;G low,rad,str;int size=1;
 for(int j=0;j<7;j++){low[j]=max(0,d[j+1]-d[j]);rad[j]=1+d[j+1]-low[j];str[j]=size;size*=rad[j];}
 vector<Bucket> z(size);for(int id:groups[key]){int k=0;
  for(int j=0;j<7;j++){int t=max(0,tabs[id].req[j]-low[j]);if(t>=rad[j])abort();k+=t*str[j];}
  Bucket one;one.n=1;one.id[0]=id;append(z[k],one);}
 for(int j=0;j<7;j++)for(int k=0;k<size;k+=rad[j]*str[j])
  for(int t=str[j];t<rad[j]*str[j];t++)append(z[k+t],z[k+t-str[j]]);
 for(int a=0;a<size;a++){int n=z[a].n;out[n]++;if(n!=3)continue;
  G g;bool ismax=true;for(int j=0;j<7;j++){int t=a/str[j]%rad[j];g[j]=low[j]+t;
   if(t+1<rad[j]&&z[a+str[j]].n==3){ismax=false;break;}}
  if(ismax){out[5]++;maximal(z[a],g,d,out);}}
}
}
#define API extern "C" __attribute__((visibility("default")))
API void ktt_init(const int*R,const int*internal,const int*gap){
 int r[45];std::fill(r,r+45,-1);for(int j=0;j<21;j++){iv[j]=internal[j];r[iv[j]]=j;}
 for(int i=0;i<84;i++){int k=0;gr[i]=gap[i];for(int j=0;j<45;j++)if(int a=R[i*45+j]){
  rv[i][k]=j;rc[i][k++]=a;if(r[j]>=0){int l=ne[i]++;ix[i][l]=r[j];cf[i][l]=a;}}
  if(k!=4)abort();}
 for(int m=1;m<255;m++){Col c;for(int j=0;j<8;j++)if(m>>j&1)c.r[c.n++]=j;cols[c.n].push_back(c);}
}
API int ktt_shape(const int*h,int k,int n){
 tabs.clear();tabs.reserve(n);groups.clear();keys.clear();mu.fill(0);width=k;
 std::fill(sample,sample+3,false);
 for(int j=0;j<k;j++){ht[j]=h[j];for(int i=0;i<h[j];i++)mu[i]++;}
 gen(0,nullptr);if((int)tabs.size()!=n)abort();for(auto&v:groups)keys.push_back(v.first);
 std::sort(keys.begin(),keys.end());return keys.size();
}
API int ktt_batch(int a,int b,long long*out){
 pending.clear();std::fill(out,out+8,0);for(int j=a;j<b;j++)group(keys[j],out);return pending.size();
}
API void ktt_copy(int*out){
 for(const Rec&t:pending){for(const P*p:{&t.la,&t.mu,&t.nu})for(int v:*p)*out++=v;
  for(int v:t.s)*out++=v;for(auto u:t.u)for(int v:u)*out++=v;
  for(int v:t.anchor)*out++=v;*out++=t.kind;}
}
API void ktt_learn(uint64_t a,uint64_t b,int d){dims[(Bits(b)<<64)|a]=d;}
'''

def rank(A):
    return DomainMatrix.from_list(A.tolist(),ZZ).rank() if len(A) else 0
def integer(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([a.numerator*(t//a.denominator) for a in f],dtype=object)
dc={};lc={}
def classify(s,u,learn):
    base=s+u@D.T
    assert min(base.ravel())>=0
    tight=np.all(base==0,axis=0)
    k=int.from_bytes(np.packbits(tight,bitorder="little").tobytes(),"little")
    if k not in dc:
        A=D[tight];m=len(A)
        if not m:d=21
        else:
            z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
                      b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
            assert z.success
            q=integer(-z.ineqlin.marginals);v=A.astype(object)@integer(z.x[:21])
            assert min(q)>=0 and min(v)>=0 and not np.any(A.T.astype(object)@q)
            assert np.all((v>0)==(q==0))
            d=21-rank(A[q>0])
        dc[k]=d
        learn(k&((1<<64)-1),k>>64,d)
    d=dc[k]
    if d!=2:return d,False
    if np.any(np.outer(u[1],u[2])!=np.outer(u[2],u[1])):
        return d,any(np.array_equal(r==0,tight) for r in base)
    for r in base:
        a=(r==0);key=np.packbits(a).tobytes()
        if key not in lc:lc[key]=21-rank(D[a])
        if lc[key]==2:return d,True
    return d,False
def ntab(ht):
    a=[sum(h>i for h in ht) for i in range(8)]
    n=math.prod(a[i]-a[j]+j-i for i,j in itertools.combinations(range(8),2))
    t=math.prod(j-i for i,j in itertools.combinations(range(8),2))
    assert n%t==0
    return n//t
def dual(h):
    return tuple(8-i for i in h[::-1])

# Count independently from the LR word rule, including full multiplicities
# at any reported stretch; avoid treating a capped count as an exact count.
def lr(la,mu,nu,m):
    from functools import lru_cache
    L=[m*int(x) for x in la];N=[m*int(x) for x in nu];mu=tuple(m*int(x) for x in mu)
    @lru_cache(None)
    def row(r,used,prev):
        if r==8:return int(used==mu)
        a=[0]*8
        def put(k,left):
            if k>r:
                return 0 if left else row(r+1,tuple(x+y for x,y in zip(used,a)),tuple(a))
            hi=min(left,mu[k]-used[k])
            if k:hi=min(hi,used[k-1]-used[k])
            if r:hi=min(hi,L[r-1]+sum(prev[:k])-L[r]-sum(a[:k]))
            out=0
            low=max(0,left-sum(mu[j]-used[j] for j in range(k+1,r+1)))
            for n in range(low,hi+1):
                a[k]=n;out+=put(k+1,left-n)
            a[k]=0
            return out
        return put(0,N[r]-L[r])
    return row(0,(0,)*8,(0,)*8)
def reconstruct(rec):
    la,mu,nu=rec[:24].reshape(3,8)
    s=rec[24:108];u=rec[108:171].reshape(3,21)
    h=np.zeros(45,np.int32)
    for j in range(9):
        h[vi[0,j]]=sum(la[:j]);h[vi[j,j]]=sum(nu[:j]);h[vi[j,8]]=sum(la)+sum(mu[:j])
    h[I]=rec[171:192]+np.array([sum(la[:V[t][1]]) for t in I])
    assert np.array_equal(R@h,s) and np.all(s+u@D.T>=0)
    return tuple(tuple(map(int,p)) for p in (la,mu,nu)),h,u

with tempfile.TemporaryDirectory() as td:
    root=pathlib.Path(td);(root/"a.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fvisibility=hidden",
                    "-shared","-fPIC",str(root/"a.cpp"),"-o",str(root/"a.so")],check=True)
    lib=C.CDLL(str(root/"a.so"))
    ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS");p64=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
    def sig(n,args,res):
        f=getattr(lib,"ktt_"+n);f.argtypes=args;f.restype=res;return f
    ci=C.c_int
    sig("init",[ptr,ptr,ptr],None)(R,np.array(I,np.int32),gr)
    shape=sig("shape",[ptr,ci,ci],ci);batch=sig("batch",[ci,ci,p64],ci);copy=sig("copy",[ptr],None)
    learn=sig("learn",[C.c_uint64,C.c_uint64,ci],None)
    a=(2,2,1,1,0,0,0,0);nu=(3,3,2,2,1,1,0,0)
    assert [lr(a,a,nu,m) for m in (1,2,3)]==[3,6,10]
    hit=False;examples={}
    for width in (2,3,4):
        allh=list(itertools.combinations_with_replacement(range(1,8),width))
        earlier=set(allh[:42]) if width==3 else set()
        earlier|={dual(h) for h in list(earlier)}
        shapes=[h for h in allh if width==2 or h<=dual(h)]
        shapes.sort(key=lambda h:(h in earlier,ntab(h),h))
        total=np.zeros(8,np.int64);hist=Counter();done=[];partial=None
        for ht in shapes:
            if time.monotonic()-T>273 or ntab(ht)>500000:break
            n=shape(np.array(ht[::-1],np.int32),width,ntab(ht))
            for j in range(0,n,96):
                if time.monotonic()-T>273:partial=(ht,j,n);break
                ans=np.zeros(8,np.int64);k=batch(j,min(j+96,n),ans);total+=ans
                hist[1,False]+=int(ans[6]);hist[2,False]+=int(ans[7])
                arr=np.empty((k,193),np.int32);copy(arr)
                for rec in arr:
                    kind=int(rec[-1]);s=rec[24:108];u=rec[108:171].reshape(3,21)
                    if kind:
                        if (width,kind) not in examples:
                            bd,h,off=reconstruct(rec);counts=[lr(*bd,m) for m in (1,2,3)]
                            assert counts==([3,5,7] if kind==1 else [3,6,10])
                            examples[width,kind]=(bd,counts)
                        continue
                    d,inside=classify(s,u,learn);hist[d,inside]+=1
                    if d<3 and not inside:continue
                    bd,h,off=reconstruct(rec)
                    print("TRIGGER",bd,"full hive",h.tolist(),"exhaustive offsets",off.tolist(),
                          "dimension/interior",d,inside,flush=True)
                    laws={0,1}
                    for m in range(1,22):
                        v=lr(*bd,m);print("exact LR",m,v,flush=True)
                        if m==1:assert v==3
                        pred=[2*m+1,math.comb(m+2,2)]
                        laws={i for i in laws if pred[i]==v}
                        if not laws:break
                    hit=True;break
                if hit:break
            if partial or hit:break
            done.append(ht)
        covered=earlier|set(done)|{dual(h) for h in done}
        print("width",width,"fresh shape reps complete",len(done),"/",len(shapes),"partial",partial,
              "shapes covered incl. earlier and dual",len(covered),"/",len(allh),
              "fresh profile counts 0,1,2,3,>=4",total[:5].tolist(),
              "maximal base-three",int(total[5]),"geometry of maxima (d,interior)",dict(hist),
              "seconds",round(time.monotonic()-T,2),flush=True)
        if width==2 and len(done)==28:assert total[:5].tolist()==[18499,253811,85132,38762,16755]
        if not hit:assert sum(hist.values())==int(total[5])
        if len(covered)<len(allh):print("unresolved reps",[h for h in shapes if h not in covered],flush=True)
        if hit or partial or time.monotonic()-T>273:break
    print("trigger found",hit,"independent LR examples by (spread,dimension)",examples,flush=True)
```
