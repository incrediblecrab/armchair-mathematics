```python
import ctypes as C, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

# Exhaust all boundaries with ONE small spread, leaving both other
# spreads unbounded. Write nu=lambda+d. If g_i=lambda_i-lambda_{i+1}
# exceeds d_{i+1}, skew rows i and i+1 have no common column, even
# after stretching. Clipping g_i to d_{i+1} preserves every H(M).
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
# Adding the column (1^k) to both lambda and nu adds min(j,k)
# to the hive entry (i,j), regardless of the tableau.
inc=np.array([R@np.array([min(j,k) for i,j in V],np.int32) for k in range(1,8)])
assert np.all((inc==0)|(inc==1)) and inc.sum(0).max()==1
gaprow=np.where(inc.sum(0),inc.argmax(0),-1).astype(np.int32)
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <vector>
namespace {
using namespace std;
using P=array<int,8>;using G=array<int,7>;using V=array<int,21>;using S=array<int,84>;
using H=array<int,45>;using Bits=unsigned __int128;
int nr[84],idx[84][4],cf[84][4],rv[84][4],rc[84][4],iv[21],gr[84];
int f(int i,int j){return j*(j+1)/2+i;}
int dot(int i,const V&v){int z=0;for(int k=0;k<nr[i];k++)z+=cf[i][k]*v[idx[i][k]];return z;}
int hv(int i,const H&v){int z=0;for(int k=0;k<4;k++)z+=rc[i][k]*v[rv[i][k]];return z;}
struct Tab{V v;array<signed char,84>s;G req;};
struct Bucket{int n=0,id[3]{};};
void append(Bucket&x,const Bucket&y){
 if(x.n==4||!y.n)return;
 if(x.n+y.n>=4){x.n=4;return;}
 for(int j=0;j<y.n;j++)x.id[x.n++]=y.id[j];
}
struct Col{int n,r[8];};
vector<Col> cols[8];int width,ht[5],x[8][8];P d,mu;vector<Tab> tabs;
unordered_map<int,vector<int>> groups;
struct Rec{P la,mu,nu;S s;V v[3];};
vector<Rec> uncertain;long long stat0[10];
struct Hash{size_t operator()(Bits x)const{return uint64_t(x)^(uint64_t(x>>64)*0x9e3779b97f4a7c15ull);}};
unordered_map<Bits,int,Hash> dims;
void gen(int k,const Col*prev){
 if(k==width){
  int key=0;for(int j=0;j<8;j++)key|=d[j]<<(3*j);
  H h{};for(int j=1;j<=8;j++){int t=0;for(int i=1;i<=j;i++){t+=x[j-1][i-1];
    // h(i,j) is the number of entries <=i in the first j skew rows.
    h[f(i,j)]=h[f(min(i,j-1),j-1)]+t;}}
  Tab t{};for(int j=0;j<21;j++)t.v[j]=h[iv[j]];
  for(int i=0;i<84;i++){int v=hv(i,h);if(v < -8 || v>8)abort();t.s[i]=v;
   if(gr[i]>=0)t.req[gr[i]]=max(t.req[gr[i]],-v);else if(v<0)abort();}
  groups[key].push_back(tabs.size());tabs.push_back(t);return;
 }
 for(const Col&c:cols[ht[k]]){
  bool ok=true;if(prev)for(int j=0;j<c.n;j++)if(prev->r[j]>c.r[j]){ok=false;break;}
  if(!ok)continue;
  for(int j=0;j<c.n;j++){x[c.r[j]][j]++;d[c.r[j]]++;}
  gen(k+1,&c);
  for(int j=0;j<c.n;j++){x[c.r[j]][j]--;d[c.r[j]]--;}
 }
}
bool tighten(const S&s,V&lo,V&hi,Bits tight,bool only){
 bool change=true;while(change){change=false;for(int i=0;i<84;i++){
  if(only&&!(tight>>i&1))continue;int mx=s[i];
  for(int k=0;k<nr[i];k++)mx+=cf[i][k]>0?hi[idx[i][k]]:-lo[idx[i][k]];
  if(mx<0)return false;
  for(int k=0;k<nr[i];k++){int j=idx[i][k];
   if(cf[i][k]>0){int t=hi[j]-mx;if(t>lo[j]){lo[j]=t;change=true;}}
   else{int t=lo[j]+mx;if(t<hi[j]){hi[j]=t;change=true;}}}
 }}return true;
}
void three(const Bucket&b,const G&g,const P&dd){
 const Tab*t[3]={&tabs[b.id[0]],&tabs[b.id[1]],&tabs[b.id[2]]};
 Bits zero[3]{},tight;S s{};
 for(int i=0;i<84;i++){
  int base=gr[i]<0?0:g[gr[i]];
  for(int j=0;j<3;j++){int z=t[j]->s[i]+base;if(z<0)abort();if(!z)zero[j]|=(Bits)1<<i;}
  s[i]=t[0]->s[i]+base;
 }
 tight=zero[0]&zero[1]&zero[2];
 V v,w;int p=-1,q=-1;
 for(int j=0;j<21;j++){v[j]=t[1]->v[j]-t[0]->v[j];w[j]=t[2]->v[j]-t[0]->v[j];if(v[j])p=j;}
 if(p<0)abort();
 for(int j=0;j<21;j++)if(v[p]*w[j]!=w[p]*v[j]){q=j;break;}
 int d0=0;auto it=dims.find(tight);
 if(it!=dims.end())d0=it->second;
 else{
  // At the barycenter both tableau differences are reversible.
  // Removing pivot coordinates quotients out their real span.
  V l,h;l.fill(-1);h.fill(1);l[p]=h[p]=0;if(q>=0)l[q]=h[q]=0;
  S nil{};if(!tighten(nil,l,h,tight,true))abort();
  bool rigid=true;for(int j=0;j<21;j++)if(l[j]||h[j])rigid=false;
  if(rigid){d0=q<0?1:2;dims.emplace(tight,d0);}
 }
 if(d0==1){stat0[6]++;return;}
 if(d0==2&&q>=0){
  // In their 2-D affine span an anchor is relative-interior iff no
  // extra row is tight there compared with the barycenter.
  if(zero[0]!=tight&&zero[1]!=tight&&zero[2]!=tight){stat0[7]++;return;}
 }
 Rec a{};a.mu=mu;
 for(int i=6;i>=0;i--)a.la[i]=a.la[i+1]+g[i];
 for(int i=0;i<8;i++)a.nu[i]=a.la[i]+dd[i];
 a.s=s;a.v[0]=t[0]->v;a.v[1]=t[1]->v;a.v[2]=t[2]->v;uncertain.push_back(a);
}
int cap,nodes,stop;long long cnt;bool cut;
void dfs(const S&s,V l,V h){
 if(++nodes>cap){cut=true;return;}if(!tighten(s,l,h,0,false))return;
 int at=-1;for(int j=0;j<21;j++)if(l[j]<h[j]&&(at<0||h[j]-l[j]<h[at]-l[at]))at=j;
 if(at<0){cnt++;return;}
 int lo=l[at],hi=h[at];for(int k=lo;k<=hi;k++){l[at]=h[at]=k;dfs(s,l,h);if(cut||cnt>=stop)return;}
}
}
#define API extern "C" __attribute__((visibility("default")))
API void ktt_init(const int*R,const int*internal,const int*gap){
 int rev[45];std::fill(rev,rev+45,-1);for(int j=0;j<21;j++){iv[j]=internal[j];rev[iv[j]]=j;}
 for(int i=0;i<84;i++){int k=0;gr[i]=gap[i];for(int j=0;j<45;j++)if(int a=R[45*i+j]){
  rv[i][k]=j;rc[i][k++]=a;if(rev[j]>=0){int l=nr[i]++;idx[i][l]=rev[j];cf[i][l]=a;}}if(k!=4)abort();}
 for(int i=1;i<255;i++){Col c{};for(int j=0;j<8;j++)if(i>>j&1)c.r[c.n++]=j;cols[c.n].push_back(c);}
}
API void ktt_shape(const int*heights,int k,long long*out){
 width=k;tabs.clear();groups.clear();uncertain.clear();mu.fill(0);d.fill(0);
 std::fill(stat0,stat0+10,0);
 for(int j=0;j<k;j++){ht[j]=heights[j];for(int i=0;i<ht[j];i++)mu[i]++;}
 gen(0,nullptr);stat0[0]=tabs.size();stat0[1]=groups.size();
 for(const auto&[key,ids]:groups){
  P dd;for(int j=0;j<8;j++)dd[j]=(key>>(3*j))&7;
  G low,rad,str;int size=1;
  for(int j=0;j<7;j++){
   low[j]=std::max(0,dd[j+1]-dd[j]);rad[j]=1+dd[j+1]-low[j];str[j]=size;size*=rad[j];}
  std::vector<Bucket> z(size);
  for(int id:ids){int at=0;for(int i=0;i<7;i++){
   int need=std::max(tabs[id].req[i],low[i])-low[i];if(need>=rad[i])abort();at+=str[i]*need;}
   Bucket one;one.n=1;one.id[0]=id;append(z[at],one);}
  // Product-of-chains prefix sums. The two sets of tableaux in an
  // addition are disjoint, so saturation at four is exact for this test.
  for(int i=0;i<7;i++)for(int a=0;a<size;a+=rad[i]*str[i])
   for(int t=str[i];t<rad[i]*str[i];t++)append(z[a+t],z[a+t-str[i]]);
  for(int a=0;a<size;a++){
   int n=z[a].n;if(n<3){stat0[2+n]++;continue;}if(n==4){stat0[5]++;continue;}
   G g;for(int i=0;i<7;i++)g[i]=low[i]+a/str[i]%rad[i];three(z[a],g,dd);}
 }
 stat0[8]=uncertain.size();stat0[9]=dims.size();
 std::copy(stat0,stat0+10,out);
}
API void ktt_copy(int*out){
 for(const Rec&r:uncertain){for(const P*a:{&r.la,&r.mu,&r.nu})for(int v:*a)*out++=v;
  for(int t:r.s)*out++=t;for(const V&v:r.v)for(int t:v)*out++=t;}
}
API int ktt_count(const int*sl,int limit,int budget){
 S s;std::copy(sl,sl+84,s.begin());int n=20*(*std::max_element(s.begin(),s.end()));
 V l,h;l.fill(-n);h.fill(n);cap=budget;nodes=0;stop=limit;cnt=0;cut=false;
 dfs(s,l,h);return cut?-1:cnt;
}
'''
def rank(A):
    return DomainMatrix.from_list(A.tolist(),ZZ).rank() if len(A) else 0
def integer(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([a.numerator*(t//a.denominator) for a in f],dtype=object)
dc={};lc={}
def geometry(base):
    tight=np.all(base==0,axis=0);key=np.packbits(tight).tobytes()
    if key not in dc:
        A=D[tight];m=len(A)
        if not m:dc[key]=21
        else:
            z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
                      b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
            assert z.success
            q=integer(-z.ineqlin.marginals);v=A.astype(object)@integer(z.x[:21])
            assert min(q)>=0 and min(v)>=0 and not np.any(A.T.astype(object)@q) and np.all((q==0)==(v>0))
            dc[key]=21-rank(A[q>0])
    d=dc[key]
    if d!=2:return d,False
    for row in base:
        t=row==0;k=np.packbits(t).tobytes()
        if k not in lc:lc[k]=21-rank(D[t])
        if lc[k]>=2:return d,True
    return d,False

with tempfile.TemporaryDirectory() as td:
    root=pathlib.Path(td);(root/"a.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fvisibility=hidden",
                    "-shared","-fPIC",str(root/"a.cpp"),"-o",str(root/"a.so")],check=True)
    lib=C.CDLL(str(root/"a.so"));ci=C.c_int
    ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS");p64=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
    def sig(n,args,res):
        f=getattr(lib,"ktt_"+n);f.argtypes=args;f.restype=res;return f
    sig("init",[ptr,ptr,ptr],None)(R,np.array(I,np.int32),gaprow)
    shape=sig("shape",[ptr,ci,p64],None);copy=sig("copy",[ptr],None);count=sig("count",[ptr,ci,ci],ci)
    # First check the known three-tableau boundary by a separate enumeration.
    a=(2,2,1,1,0,0,0,0);nu=(3,3,2,2,1,1,0,0)
    h0=np.array([sum(min(p,j)+min(i,min(k,j)+max(0,min(j-p,q-k)))
                     for p,q,k in [(2,2,0),(4,4,2)]) for i,j in V],np.int32)
    assert [count(m*(R@h0),1000,2000000) for m in (1,2,3)]==[3,6,10]
    hit=False
    for width in (1,2,3,4):
        total=np.zeros(10,np.int64);hist=Counter();done=0
        shapes=list(itertools.combinations_with_replacement(range(1,8),width))
        for ht in shapes:
            if time.monotonic()-T>265:break
            ans=np.zeros(10,np.int64);shape(np.array(ht[::-1],np.int32),width,ans)
            total[:9]+=ans[:9];total[9]=ans[9]
            hist[1,True,False]+=int(ans[6]);hist[2,False,False]+=int(ans[7])
            arr=np.empty((int(ans[8]),24+84+63),np.int32);copy(arr)
            for row in arr:
                la,mu,nu=row[:24].reshape(3,8);s=row[24:108];v=row[108:].reshape(3,21)
                u=v-v[0];base=s+u@D.T;assert min(base.ravel())>=0
                d,inside=geometry(base);col=not np.any(np.outer(u[1],u[2])!=np.outer(u[2],u[1]))
                hist[d,col,inside]+=1
                if d<3 and not inside:continue
                h=np.zeros(45,np.int32)
                for j in range(9):
                    h[vi[0,j]]=sum(la[:j]);h[vi[j,j]]=sum(nu[:j]);h[vi[j,8]]=sum(la)+sum(mu[:j])
                h[I]=v[0]+np.array([sum(la[:V[t][1]]) for t in I])
                assert np.array_equal(R@h,s)
                print("TRIGGERED boundary",la.tolist(),mu.tolist(),nu.tolist(),"hive",h.tolist(),
                      "three offsets",u.tolist(),"dimension",d,"interior",inside,flush=True)
                laws={0,1}
                for m in range(1,22):
                    pred=[2*m+1,math.comb(m+2,2)];stop=max(pred)+1
                    n=count(m*s,stop,100000000)
                    print("scale",m,"exact" if 0<=n<stop else "lower bound" if n==stop else "node limit",n,flush=True)
                    if m==1:assert n==3
                    if n<0:break
                    laws={i for i in laws if n==pred[i]}
                    if not laws:break
                hit=True;break
            done+=1
            if hit:break
        print("small spread",width,"shapes completed",done,"of",len(shapes),
              "SSYTs",int(total[0]),"shape/content pairs",int(total[1]),
              "reduced gap profiles by base count 0,1,2,3,>=4",
              [*map(int,total[2:5]),sum(hist.values()),int(total[5])],
              "base-three by (span,collinear,interior)",dict(hist),"fallback cases",int(total[8]),
              "elapsed",round(time.monotonic()-T,2),flush=True)
        if hit or done<len(shapes):break
    print("trigger found",hit)
```
