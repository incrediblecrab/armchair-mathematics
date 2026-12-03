```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
import ctypes as ct, subprocess, shutil
from pysat.solvers import Solver

# Make the large blue pencil vertical in the dual affine plane. There
# are now only 12 or 13 nonvertical wires. At each vertical slice ALL
# exterior blue wires must cross a red wire, and some pure red vertex
# must lie on that same slice. Away from the slices each crossing has
# exactly one owner. No generic perturbation splits a vertical slice.
def pts(m): return tuple(i for i in range(m.bit_length()) if m>>i&1)
def mask(xs): return sum(1<<i for i in xs)
def full(G,A):
    G=list(G); A=list(A); G.extend(1<<i for i in pts(511^sum(G)))
    for i,j in combinations(range(9),2):
        m=(1<<i)|(1<<j)
        if all(m&x!=m for x in G+A): A.append(m)
    return tuple(sorted(G)),tuple(sorted(A))
D={i:full(*x) for i,x in {
  5161:((66,129),(11,21,38,504)),5164:((504,),(11,21,38)),
  9037:((10,36,65),(13,22,504)),9038:((36,66,129),(13,22,504)),
  9039:((504,),(13,22)),9040:((3,504),(13,22)),
  13300:((18,33),(15,504)),13301:((20,34,65),(15,504)),13302:((504,),(15,)),
  13975:((496,),(19,37,73,142)),41164:((20,34,65),(271,496)),41165:((24,36,66,129),(271,496))}.items()}
pairs=[(13975,41165),(9040,13302),(13302,9037),(13302,9038),(13302,13302),
       (9040,5161),(9040,9037),(9040,9038),(9040,9040),(9040,13300),
       (9040,13301),(9040,41164),(5164,9037),(5164,9038),(5164,13301),
       (5164,41164),(9039,13301)]

@lru_cache(None)
def autos(S):
    G,A=S; cells=defaultdict(list); n=sum(g.bit_count() for g in G)
    for i in range(n):
        cells[next(g.bit_count() for g in G if g>>i&1),tuple(sorted(q.bit_count() for q in A if q>>i&1))].append(i)
    cells=list(cells.values()); ans=[]
    for pp in product(*(permutations(c) for c in cells)):
        g=list(range(n))
        for c,q in zip(cells,pp):
            for i,j in zip(c,q): g[i]=j
        def im(q):return mask(g[i] for i in pts(q))
        if all(im(q) in G for q in G) and all(im(q) in A for q in A): ans.append(tuple(g))
    return ans

@lru_cache(None)
def initial(S):
    # Enumerate *uncut* red slope orders, and intercept orders inside
    # parallel families. The vertical direction is fixed by blue, not red.
    G,A=S;n=sum(g.bit_count() for g in G); M=len(A); f=[]; nv=0
    cg={i:h for h,q in enumerate(G) for i in pts(q)}
    pl={(i,j):h for h,q in enumerate(A) for i in pts(q) for j in pts(q) if i!=j}
    def var():
        nonlocal nv
        nv+=1;return nv
    def order(n):
        o={}
        for i,j in combinations(range(n),2):
            z=var();o[i,j]=z;o[j,i]=-z
        for i,j,k in combinations(range(n),3):
            u,v,w=o[i,j],o[j,k],o[k,i];f.extend(((u,v,w),(-u,-v,-w)))
        return o
    O=order(len(G));T=order(M);Y={}
    for q in G:
        pp=pts(q)
        for (i,j),v in order(len(pp)).items():Y[pp[i],pp[j]]=v
    def precedes(i,j):return -Y[i,j] if cg[i]==cg[j] else O[cg[i],cg[j]]
    aa=autos(S)
    for i in range(n):
        for j in {g[i] for g in aa}-{i}:f.append((precedes(i,j),))
        aa=[g for g in aa if g[i]==i]
    for e,q in enumerate(A):
        for k in range(n):
            if q>>k&1:continue
            v=var()
            for i in pts(q):
                if cg[i]==cg[k]:
                    z=Y[i,k];f.extend(((-v,z),(v,-z)))
                else:
                    z=O[cg[i],cg[k]];w=T[pl[i,k],e]
                    f.extend(((-z,-v,w),(-z,v,-w),(z,-v,-w),(z,v,w)))
    keep=sorted({abs(v) for dic in (O,Y) for v in dic.values()}); out=[]
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            p=tuple(sorted(range(n),key=lambda i:sum(precedes(j,i) in m for j in range(n) if j!=i)))
            # y -> -y reverses the complete initial order without altering
            # which family is vertical. Recanonicalize after reversal.
            if p<=min(tuple(g[j] for j in reversed(p)) for g in autos(S)):
                out.append(tuple(tuple(i for i in p if cg[i]==h) for h in sorted(range(len(G)),key=lambda h:min(p.index(i) for i in pts(G[h])))))
            s.add_clause([-v if v in m else v for v in keep])
    return tuple(out)

cpp=r'''
#include <algorithm>
#include <vector>
#include <cstring>
#include <cstdint>
using U=uint32_t;
inline int pc(U x){return __builtin_popcount(x);}
inline int id(U x){return __builtin_ctz(x);}
struct E{
 int n,m,K,N,M,A,B,allR,allB,unsafe,lim,kinds,ev[30],be[10],bs[10],sig[9][6],duplicate[9],ri[14][14],bi[14][14],init[14],p[14],cap[5],nt=0;
 int nodes=0,status=0;
 void rev(int a,int len){std::reverse(p+a,p+a+len);}
 // Enumerate disjoint simultaneous blocks from top to bottom. Singleton
 // reds simply meet the vertical blue; block size >1 consumes a red
 // vertex. Every block containing finite blues must have exactly one red.
 void slice(int a,int v,int rm,int bm,int um,int br,int used,int prev,int nr,int hit){
  if(status)return;
  if(a==N){
   if(!unsafe||hit){for(int j=0;j<m;j++)--cap[j];
    dfs(rm,bm,um,br,used|(1<<v),-1);
    for(int j=0;j<m;j++)++cap[j];
   }return;
  }
  int i=p[a];
  if(i<n)slice(a+1,v,rm,bm,um,br,used,prev,nr,hit);
  int rr=i<n?(1<<i):0,bb=i<n?0:(1<<(i-n));
  for(int b=a+1;b<N&&!status;b++){
   if(init[p[b-1]]>=init[p[b]])break;
   int t=p[b];if(t<n)rr|=1<<t;else bb|=1<<(t-n);
   if(!rr)continue;
   if(!bb){
    int e=ri[p[a]][p[a+1]];
    if(e>=0 && ev[e]==rr && (rm>>e&1)){
     rev(a,b-a+1);slice(b+1,v,rm^(1<<e),bm,um,br,used,prev,nr+1,1);rev(a,b-a+1);
    }
   }else if(pc(rr)==1){
    if(sig[v][id(bb)]==int(bb)){
     rev(a,b-a+1);slice(b+1,v,rm,bm,um,br&~rr,used,prev,nr,hit);rev(a,b-a+1);
    }
   }else break;
  }
 }
 void dfs(int rm,int bm,int um,int br,int used,int last){
  if(status)return;if(++nodes>lim){status=-1;return;}
  int left=K-pc(used);
  if(!rm&&!bm&&!left){
   bool done=true;for(int j=0;j<m;j++)if(cap[j])done=false;
   if(done){if(!unsafe||(!um&&!br))status=1;return;}
  }
  if(unsafe&&pc(rm)<left+pc(um))return;
  int extra=0;
  for(int j=0;j<m;j++){
   int need=left;
   for(int f=0;f<B;f++)if((bm>>f&1)&&(be[f]>>j&1))need++;
   int x=cap[j]-need;
   if(x<(unsafe&&(um>>j&1)?2:0))return;extra+=x;
  }
  if(unsafe && pc(rm)>left*n/2+extra/2)return;
  // A generic perturbation within each open strip only commutes
  // disjoint events. Lexicographically first chronology never takes a
  // block entirely to the left of the immediately previous one.
  for(int a=0;a<N-1&&!status;a++){
   int rr=0,bb=0;
   for(int b=a;b<N;b++){
    if(b>a&&init[p[b-1]]>=init[p[b]])break;
    int i=p[b];if(i<n)rr|=1<<i;else bb|=1<<(i-n);
    if(b==a||!rr||!bb)continue;
    int rc=pc(rr),bc=pc(bb);if(rc>1&&bc>1)break;
    if(b<last)continue;
    int r2=rm,b2=bm,u2=um,v2=br;
    if(rc>1){
     int i=id(rr),j=id(rr&(rr-1)),e=ri[i][j];
     if(e<0||!(rm>>e&1)||ev[e]!=rr)continue;
     r2^=1<<e;u2&=~bb;
    }else if(bc>1){
     int i=id(bb),j=id(bb&(bb-1)),e=bi[i][j];
     if(e<0||!(bm>>e&1)||be[e]!=bb)continue;
     b2^=1<<e;v2&=~rr;
    }
    bool ok=true;
    for(int j=0;j<m;j++)if(bb>>j&1){cap[j]-=rc;if(cap[j]<left)ok=false;}
    if(ok){rev(a,b-a+1);dfs(r2,b2,u2,v2,used,a);rev(a,b-a+1);}
    for(int j=0;j<m;j++)if(bb>>j&1)cap[j]+=rc;
   }
  }
  if(left&&!status)for(int v=0;v<K&&!status;v++)if(!(used>>v&1) && !(duplicate[v]&~used))
   slice(0,v,rm,bm,um,br,used,last,0,0);
 }
 int run(const int*x,const int*arr,int limit,int u){
  n=*x++;m=*x++;K=*x++;A=*x++;B=*x++;N=n+m;lim=limit;unsafe=u;allR=(1<<n)-1;allB=(1<<m)-1;
  std::memset(ri,-1,sizeof(ri));std::memset(bi,-1,sizeof(bi));
  for(int e=0;e<A;e++){ev[e]=*x++;for(int i=0;i<n;i++)if(ev[e]>>i&1)
   for(int j=0;j<n;j++)if(ev[e]>>j&1)ri[i][j]=e;}
  for(int f=0;f<B;f++){be[f]=*x++;for(int i=0;i<m;i++)if(be[f]>>i&1)
   for(int j=0;j<m;j++)if(be[f]>>j&1)bi[i][j]=f;}
  for(int v=0;v<K;v++){
   for(int i=0;i<m;i++)sig[v][i]=*x++;
   for(int w=0;w<v;w++)if(std::equal(sig[v],sig[v]+m,sig[w]))duplicate[v]|=1<<w;
  }
  int roots=*arr++;
  for(int k=0;k<roots&&!status;k++){
   for(int i=0;i<N;i++){p[i]=*arr++;init[p[i]]=i;}
   for(int j=0;j<m;j++)cap[j]=n;
   dfs((1<<A)-1,(1<<B)-1,u?allB:0,u?allR:0,0,-1);
  }return status;
 }
};
extern "C" int run(const int*x,const int*y,int limit,int u,int*nodes){E e{};int r=e.run(x,y,limit,u);*nodes=e.nodes;return r;}
'''
tmp=TemporaryDirectory(); dr=Path(tmp.name)
(dr/"v.cpp").write_text(cpp)
subprocess.run([shutil.which("c++") or "g++","-std=c++14","-O3","-shared","-fPIC",str(dr/"v.cpp"),"-o",str(dr/"v.so")],check=True)
I=ct.c_int;fn=ct.CDLL(str(dr/"v.so")).run
fn.argtypes=[ct.POINTER(I),ct.POINTER(I),I,I,ct.POINTER(I)]
def prepare(S,Z):
    G,A=S; H,B=Z;n=sum(x.bit_count() for x in G);v=max(H,key=int.bit_count);F=pts(v)
    ext=pts(((1<<sum(x.bit_count() for x in H))-1)^v);m=len(ext);K=len(F)
    assert m<=5 and K<=9 and len(A)<30
    def ex(q):return mask(k for k,i in enumerate(ext) if q>>i&1)
    oth=[ex(q) for q in B if not q&v]
    sig=[next(ex(q) for q in B if q>>i&1 and q>>j&1) for i in F for j in ext]
    words=[n,m,K,len(A),len(oth),*A,*oth,*sig]
    gs=[tuple(pts(ex(q))) for q in H if q!=v]
    aa=[tuple(ext.index(g[i]) for i in ext) for g in autos(Z) if all(v>>g[i]&1 for i in F)]
    blue=[]
    for perm in permutations(gs):
        for blocks in product(*(permutations(q) for q in perm)):
            p=sum(blocks,())
            if p==min(tuple(g[i] for i in p) for g in aa):blue.append(tuple(tuple(n+j for j in q) for q in blocks))
    return (I*len(words))(*words),blue
def merge(red,blue):
    for ids in combinations(range(len(red)+len(blue)),len(red)):
        S=set(ids);r=iter(red);b=iter(blue)
        yield sum((next(r) if h in S else next(b) for h in range(len(red)+len(blue))),())
def call(w,ps,budget,u):
    ar=[len(ps),*(i for p in ps for i in p)];nn=I()
    ans=fn(w,(I*len(ar))(*ar),budget,int(u),ct.byref(nn))
    return ans,nn.value
def st(P):
    def d(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    p=(1,0,0)
    return (tuple(sorted({mask(i for i,x in enumerate(P) if not d(p,q,x)) for q in P})),
            tuple(sorted({mask(i for i,x in enumerate(P) if not d(q,r,x)) for q,r in combinations(P,2) if d(p,q,r)})))
ctrl=(st([(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)]),st([(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]))
for S,Z in (ctrl,ctrl[::-1]):
    w,bs=prepare(S,Z)
    assert any(call(w,list(merge(r,b)),5000000,False)[0]==1 for r in initial(S) for b in bs)
print("Both rational controls admit a sweep with simultaneous vertical slices.",flush=True)
start=monotonic(); jobs=[]
for a,b in pairs:
    choices=[]
    for r,z in sorted({(a,b),(b,a)}):
        if max(x.bit_count() for x in D[z][0])<5:continue
        w,bs=prepare(D[r],D[z]);rs=initial(D[r])
        choices.append((len(rs)*len(bs),r,z,w,bs,rs))
    size,r,z,w,bs,rs=min(choices,key=lambda q:q[:3]);jobs.append((size,a,b,w,bs,rs))
print("Marginal initial-order branch counts:",[(a,b,k) for k,a,b,*_ in sorted(jobs)],flush=True)
closed=[];other=[];cnt=Counter();nodes=0
for k,a,b,w,bs,rs in sorted(jobs):
    if monotonic()-start>244:other.append((a,b));continue
    for r,bb in product(rs,bs):
        if monotonic()-start>244:break
        pp=list(merge(r,bb));ans,n=call(w,pp,4000000,True);cnt[ans]+=1;nodes+=n
        if ans==-1:
            for j in range(0,len(pp),8):
                if monotonic()-start>244:break
                ans,n=call(w,pp[j:j+8],6000000,True);cnt[ans]+=1;nodes+=n
                if ans:break
            else:continue
            break
        if ans:print("Full sweep SAT: pair",a,b,"marginal orders",r,bb,flush=True);break
    else:
        closed.append((a,b));print("All slices UNSAT",a,b,"elapsed",round(monotonic()-start,1),flush=True);continue
    other.append((a,b))
print("Exhausted",closed,"outstanding",other,"branch results",dict(cnt),"nodes",nodes,"seconds",round(monotonic()-start,1))
tmp.cleanup()
```
