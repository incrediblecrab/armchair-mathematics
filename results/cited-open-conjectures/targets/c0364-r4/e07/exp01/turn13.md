```python
import ctypes as C, itertools, math, pathlib, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

# Search actual rank-eight boundaries, including noncollinear fibers. Each
# set of up to three column-Pieri anchors is tested at ALL positive integral
# multiplicities, not just at the sum with coefficients one.
start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
rows=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        vs=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in vs):
            r=np.zeros(45,np.int32)
            for v,t in zip(vs,(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r)
R=np.array(rows);D=np.ascontiguousarray(R[:,I])
rowidx={tuple(r):k for k,r in enumerate(R)}
perms=[]
for perm in itertools.permutations(range(3)):
    def rot(p):
        i,j=p;t=(i,j-i,8-j)
        return t[perm[0]],8-t[perm[2]]
    vp=[vi[rot(v)] for v in V]
    perms.append([rowidx[tuple(r[vp])] for r in R])
perms=np.array(perms)

def delta(i,j):
    v=np.zeros(45,np.int32);v[vi[i+1,j]]=1;v[vi[i,j]]=-1
    return v
for j in range(1,8):
    for i in range(j):
        assert tuple(delta(i,j+1)-delta(i,j)) in rowidx
        assert tuple(delta(i,j)-delta(i+1,j+1)) in rowidx
        assert (i+1)*(8-j)<=20
# The two telescoping inequalities above bound each fixed-boundary
# offset coordinate by 20*max(s); this is not a partition cutoff.

gen={}
for p,q in itertools.product(range(9),repeat=2):
    for k in range(max(0,p+q-8),min(p,q)+1):
        h=np.array([min(p,j)+min(i,min(k,j)+max(0,min(j-p,q-k))) for i,j in V],np.int32)
        s=R@h;assert min(s)>=0
        if np.any(s):gen.setdefault(s.tobytes(),((p,q,k),s,h))
G=list(gen.values());SL=np.array([t[1] for t in G]);ng=len(G)
idx={v.tobytes():j for j,v in enumerate(SL)}
maps=np.array([[idx.get(s[g].tobytes(),-1) for s in SL] for g in perms])
def families(k):
    X=np.array(list(itertools.combinations(range(ng),k)),np.int32)
    rad=(ng+1)**np.arange(k-1,-1,-1,dtype=np.int64)
    key=X@rad
    for mp in maps:
        im=np.sort(mp[X],axis=1)
        good=im[:,0]>=0
        key[good]=np.minimum(key[good],im[good]@rad)
    ks,w=np.unique(key,return_counts=True)
    rep=((ks[:,None]//rad)%(ng+1)).astype(np.int32)
    return rep,w

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <utility>
using namespace std;
using P=pair<int,int>;using Vec=array<int,21>;
vector<P> R[84];int cnt,limit,visits,nodecap,*answers;bool aborted;
extern "C" void init(const int *D){
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)if(D[21*i+j])R[i].push_back({j,D[21*i+j]});
}
bool tighten(const int*s,const bool*tight,Vec&l,Vec&h){
 bool changed=true;
 while(changed){changed=false;for(int i=0;i<84;i++){
  if(tight&&!tight[i])continue;
  int a=tight?0:s[i];for(auto[j,b]:R[i])a+=(b>0?h[j]:-l[j]);
  if(a<0)return false;
  for(auto[j,b]:R[i])if(b>0){int k=h[j]-a;if(l[j]<k){l[j]=k;changed=true;}}
   else{int k=l[j]+a;if(h[j]>k){h[j]=k;changed=true;}}
 }}
 return true;
}
void dfs(const int*s,Vec l,Vec h){
 if(++visits>nodecap){aborted=true;return;}
 if(!tighten(s,nullptr,l,h))return;
 int at=-1;
 for(int j=0;j<21;j++)if(l[j]<h[j]&&(at<0||h[j]-l[j]<h[at]-l[at]))at=j;
 if(at<0){for(int i=0;i<84;i++){int a=s[i];for(auto[j,b]:R[i])a+=b*l[j];if(a<0)abort();}
  if(answers)copy(l.begin(),l.end(),answers+cnt*21);cnt++;return;}
 int a=l[at],b=h[at];for(int k=a;k<=b;k++){l[at]=h[at]=k;dfs(s,l,h);
  if(cnt==limit||aborted)return;}
}
extern "C" int listpts(const int*s,int stop,int*w,int cap){
 int M=*max_element(s,s+84);Vec l,h;l.fill(-20*M);h.fill(20*M);
 visits=cnt=0;limit=stop;nodecap=cap;answers=w;aborted=false;dfs(s,l,h);return aborted?-1:cnt;
}
extern "C" void batch(const int*s,int n,int*counts,int*w){
 for(int i=0;i<n;i++)counts[i]=listpts(s+84*i,4,w+84*i,2000000);
}
// At the barycenter of all three base points their difference space
// is reversible. Kill pivot coordinates using that space. If interval
// arithmetic on the REAL unit box forces zero, span dimension is exact.
extern "C" int dimfast(const int*s,const int*w){
 Vec a,b;for(int j=0;j<21;j++){a[j]=w[21+j]-w[j];b[j]=w[42+j]-w[j];}
 bool tight[84];for(int i=0;i<84;i++){int t=3*s[i];for(auto[j,v]:R[i])
    t+=v*(w[j]+w[21+j]+w[42+j]);tight[i]=(t==0);}
 int p=-1,q=-1;for(int i=0;i<21;i++)if(a[i]){p=i;break;}if(p<0)abort();
 for(int j=0;j<21;j++)if(a[p]*b[j]!=a[j]*b[p]){q=j;break;}
 Vec lo,hi;lo.fill(-1);hi.fill(1);lo[p]=hi[p]=0;if(q>=0)lo[q]=hi[q]=0;
 if(!tighten(nullptr,tight,lo,hi))abort();
 for(int j=0;j<21;j++)if(lo[j]||hi[j])return 0;
 return q<0?1:2;
}
'''
tmp=tempfile.TemporaryDirectory();root=pathlib.Path(tmp.name)
(root/"f.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",
                str(root/"f.cpp"),"-o",str(root/"f.so")],check=True)
lib=C.CDLL(str(root/"f.so"))
ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
def sig(n,args,res):
    f=getattr(lib,n);f.argtypes=args;f.restype=res;return f
ci=C.c_int
sig("init",[ptr],None)(D)
batch=sig("batch",[ptr,ci,ptr,ptr],None)
dfast=sig("dimfast",[ptr,ptr],ci)
points=sig("listpts",[ptr,ci,ptr,ci],ci)
def rat(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    return np.array([a.numerator*(t//a.denominator) for a in f],dtype=object)
def rank(A):
    return DomainMatrix.from_list(A.tolist(),ZZ).rank() if len(A) else 0
dcache={};rcache={}
def ckey(t):
    return min(np.packbits(t[perms],axis=1).tobytes()[i*11:(i+1)*11] for i in range(6))
def dim(t):
    key=np.packbits(t[perms],axis=1)
    k=min(r.tobytes() for r in key)
    if k not in dcache:
        A=D[t];m=len(A)
        if not m:dcache[k]=21
        else:
            z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
                      b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
            assert z.success
            q=rat(-z.ineqlin.marginals);y=rat(z.x[:21]);v=A.astype(object)@y
            assert min(v)>=0 and min(q)>=0 and not np.any(A.T.astype(object)@q)
            assert np.all((v>0)==(q==0))
            dcache[k]=21-rank(A[q>0])
    return dcache[k]
def lineality(t):
    k=min(a.tobytes() for a in np.packbits(t[perms],axis=1))
    if k not in rcache:rcache[k]=21-rank(D[t])
    return rcache[k]

def boundary(h):
    E=lambda path:tuple(map(int,np.diff([h[vi[v]] for v in path])))
    la=E([(0,j) for j in range(9)]);mu=E([(i,8) for i in range(9)]);nu=E([(j,j) for j in range(9)])
    assert all(min(p)>=0 and all(a>=b for a,b in zip(p,p[1:])) for p in (la,mu,nu))
    return la,mu,nu
def candidate(ids,ms,s,w,d,l):
    h=sum(m*G[i][2] for i,m in zip(ids,ms))
    assert np.array_equal(R@h,s)
    print("TRIGGERED boundary",boundary(h),"full generating anchor",h.tolist(),
          "base internal offsets",w.tolist(),"span,lineality",d,l,flush=True)
    laws={0,1}
    for m in range(1,22):
        pred=[2*m+1,math.comb(m+2,2)]
        stop=max(pred)+1
        z=np.empty((stop,21),np.int32)
        n=points(m*s,stop,z,80000000)
        if n<0:print("node limit at scale",m,flush=True);return
        assert np.all(m*s+z[:n]@D.T>=0) and len({v.tobytes() for v in z[:n]})==n
        print("scale",m,"exact" if n<stop else "at least",n,flush=True)
        if m==1:assert n==3
        laws={i for i in laws if n==pred[i]}
        if not laws:return

stats=Counter();classes=Counter();strata=Counter();found=False;unknown=[]
dim_examples={}
print("nonzero generator slacks",ng,"start seconds",round(time.monotonic()-start,2),flush=True)
for k in (1,2,3):
    fam,weights=families(k)
    total=int(weights.sum());done=0
    # Equal slacks identify affine translates. All six triangle symmetries
    # are used, but only images lying in this particular library are counted.
    print("support size",k,"labeled families",total,"symmetry classes",len(fam),flush=True)
    for ks in np.array_split(np.arange(len(fam)),48):
        if found or time.monotonic()-start>273:break
        inds=fam[ks];ss=np.ascontiguousarray(SL[inds].sum(axis=1,dtype=np.int32))
        ct=np.empty(len(ks),np.int32);allw=np.empty((len(ks),4,21),np.int32)
        batch(ss,len(ks),ct,allw)
        for ix,n in enumerate(ct):
            if found:break
            j=int(ks[ix]);wt=int(weights[j]);ids=fam[j];s=ss[ix]
            if n<0:
                unknown.append(tuple(ids));continue
            if n!=3:
                # For n=1,2 the known stretching theorems imply dimension
                # 0,1. The generating anchor has identical tight rows at
                # every positive multiplicity, so its span stays unchanged.
                # For n>=4 the same four offsets persist at larger slacks.
                assert n in (1,2,4)
                stats[k,int(n)]+=wt;done+=wt;continue
            w=allw[ix,:3]
            base=s+w@D.T
            assert np.all(base>=0) and len({v.tobytes() for v in w})==3
            d=dfast(s,w)
            if not d:d=dim(np.all(base==0,axis=0))
            a,b=w[1]-w[0],w[2]-w[0]
            col=not np.any(np.outer(a,b)!=np.outer(b,a))
            classes[k,d,"collinear" if col else "noncollinear"]+=wt
            typ=(d,col)
            if typ not in dim_examples:
                dim_examples[typ]=(boundary(sum(G[i][2] for i in ids)),
                                   [G[i][0] for i in ids],w.tolist())
            if d>=3:
                candidate(ids,[1]*k,s,w,d,lineality(base[0]==0));found=True;break
            if d==2:
                # For a fixed subset of coefficients raised above one, all
                # translated base points have constant tight sets. Test its
                # least member. If it has four hives, all larger ones do.
                for mask in range(1<<k):
                    ms=np.array([1+((mask>>t)&1) for t in range(k)],np.int32)
                    added=(ms-1)@SL[ids]
                    if mask==(1<<k)-1:
                        # Two disjoint translates are not needed: already
                        # the pair sums of any three points give >=5.
                        strata["all raised: pair sums"]+=wt;continue
                    if mask:
                        zz=np.empty((4,21),np.int32)
                        n1=points(s+added,4,zz,2000000)
                        if n1<0:unknown.append((tuple(ids),mask));continue
                        if n1==4:
                            strata["fourth at smallest coefficients"]+=wt;continue
                        assert n1==3 and {v.tobytes() for v in zz[:3]}=={v.tobytes() for v in w}
                    ll=max(lineality(row+added==0) for row in base)
                    strata["base-three lower member, max lineality "+str(ll)]+=wt
                    if ll>=2:
                        candidate(ids,ms,s+added,w,d,ll);found=True;break
            if not found:stats[k,3]+=wt;done+=wt
        if found:break
    print("size",k,"families processed",done,"of",total,"elapsed",round(time.monotonic()-start,2),flush=True)
    if found or time.monotonic()-start>273:break
print("minimum base coefficient (4 means >=4)",dict(stats),
      "base-three by dimension and affine shape",dict(classes),
      "positive-multiplicity strata of dimension-two minima",dict(strata),
      "uncertified oracle calls",len(unknown),"counterexample found",found,
      "exact LP support orbits",len(dcache),"rank support orbits",len(rcache),
      "seconds",round(time.monotonic()-start,2))
for k,v in sorted(dim_examples.items()):print("replayable dimension/collinear",k,"(boundary,generators,offsets)",v)
tmp.cleanup()
```
