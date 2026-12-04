```python
import ctypes as C, itertools as I, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

start=time.monotonic()
def canon(w):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in w)
S=[w for w in I.product(range(4),repeat=4) if w[0]!=w[1] and w[2]!=w[3]]
idx={w:i for i,w in enumerate(S)}
oi={}
O=np.array([[oi.setdefault(canon(s+t),len(oi)) for t in S] for s in S],np.int16)
W=list(oi)
def ends(w):return (w[1],w[3],w[4],w[6]),(w[0],w[2],w[5],w[7])
def word(p,e):return e[0],p[0],e[1],p[1],p[2],e[2],p[3],e[3]
def enc(b):return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def dec(x):return np.unpackbits(np.frombuffer(x.to_bytes(109,"little"),np.uint8),bitorder="little")[:868]
pi=list(I.permutations(range(4)));back=[]
for f in pi:
    z=[]
    for w in W:
        p,e=ends(w);z.append(oi[canon(word([p[j] for j in f],[e[j] for j in f]))])
    back.append(np.argsort(z))
back=np.array(back)
T=np.full(65536,-1,np.int32)
for i,s in enumerate(S):
    for j,t in enumerate(S):
        p,e=ends(s+t);T[sum(v<<(2*k) for k,v in enumerate(p+e))]=O[i,j]
src=r'''
#include <algorithm>
#include <cstring>
#include <cstdint>
using namespace std;
using U=uint64_t;
static int n,A[32][4],d[32],ord[32],pt[4],c[32],ck[32][32],nc[32],*T;
static unsigned char *B;
static void go(int k,int used){
 if(k==n){
 int base=0,E[4];for(int j=0;j<4;j++){int u=pt[j],a=c[A[u][0]],b=c[A[u][1]];
 base|=c[u]<<(2*j); E[j]=a==b?(15^(1<<a)^(1<<c[u])):((1<<a)|(1<<b));}
 for(int a=E[0];a;a&=a-1)for(int b=E[1];b;b&=b-1)for(int f=E[2];f;f&=f-1)for(int h=E[3];h;h&=h-1)
 B[T[base|(__builtin_ctz(a)<<8)|(__builtin_ctz(b)<<10)|(__builtin_ctz(f)<<12)|(__builtin_ctz(h)<<14)]]=1;
 return;}
 int u=ord[k],forbid=0;for(int j=0;j<d[u];j++){int x=c[A[u][j]];if(x>=0)forbid|=1<<x;}
 for(int x=0;x<min(used+1,4);x++)if(!(forbid>>x&1)){
 c[u]=x;bool ok=true;for(int j=0;j<nc[k];j++){int *v=A[ck[k][j]],a=c[v[0]],b=c[v[1]],z=c[v[2]];
 if((a==b)+(a==z)+(b==z)!=1){ok=false;break;}}if(ok)go(k+1,max(used,x+1));}c[u]=-1;}
extern "C" void shore(int N,int m,int *edges,int *table,unsigned char *out){
 n=N;T=table;B=out;memset(d,0,sizeof d);memset(nc,0,sizeof nc);
 for(int j=0;j<m;j++){int u=edges[2*j],v=edges[2*j+1];A[u][d[u]++]=v;A[v][d[v]++]=u;}
 int pos[32],np=0;fill(pos,pos+n,-1);fill(c,c+n,-1);
 for(int u=0;u<n;u++)if(d[u]==2)pt[np++]=u;
 for(int k=0;k<n;k++){int best=-1,score=-1;for(int u=0;u<n;u++)if(pos[u]<0){
 int s=d[u];for(int j=0;j<d[u];j++)s+=4*(pos[A[u][j]]>=0);if(s>score)best=u,score=s;}ord[k]=best;pos[best]=k;}
 for(int u=0;u<n;u++)if(d[u]==3){int k=max({pos[A[u][0]],pos[A[u][1]],pos[A[u][2]]});ck[k][nc[k]++]=u;}go(0,0);}

// R[a,i] represents one actual labelled row of input type i.
// Col[b,q] is the actual column for labelled destination q, sorted by type.
// Bits in both are indexed by the identical, original 144 labelled states.
extern "C" void screen(int N,int lo,int hi,const U *R,const U *Col,
 const int *off,int nu,const U *req,const int *order,unsigned char *bad){
 for(int b=lo;b<hi;b++)for(int a=0;a<N;a++){
  U full=0,partial=0;bool robust=true;
  for(int z=0;z<nu;z++){
   if(req[z]&full)continue;
   U allowed=req[z]&~partial;bool hit=false;
   for(int k=0;k<49 && allowed;k++){
    int p=order[k];U bit=U(1)<<p;if(!(allowed&bit))continue;allowed^=bit;
    int i=p/7,j=p%7;const U *x=R+3*(7*a+i);bool f=true;
    for(int q=off[j];q<off[j+1];q++){
     const U *y=Col+3*(144*b+q);
     if(!((x[0]&y[0])|(x[1]&y[1])|(x[2]&y[2]))){f=false;break;}
    }
    if(f){full|=bit;hit=true;break;}partial|=bit;
   }
   if(!hit){robust=false;break;}
  }
  bad[(b-lo)*N+a]=!robust;
 }
}
'''
tmp=tempfile.TemporaryDirectory();p=Path(tmp.name)
(p/"a.cpp").write_text(src)
subprocess.run(["g++","-shared","-fPIC","-O3","-march=native",str(p/"a.cpp"),"-o",str(p/"a.so")],check=True)
lib=C.CDLL(str(p/"a.so"))
def ptr(t):return np.ctypeslib.ndpointer(t,flags="C_CONTIGUOUS")
ip,bp,up=map(ptr,(np.int32,np.uint8,np.uint64))
lib.shore.argtypes=[C.c_int,C.c_int,ip,ip,bp];lib.shore.restype=None
lib.screen.argtypes=[C.c_int,C.c_int,C.c_int,up,up,ip,C.c_int,up,ip,bp];lib.screen.restype=None

def key(n,E):
    A=[[0]*n for _ in range(n)]
    for u,v in E:
        A[u][v]+=1
        if u!=v:A[v][u]+=1
    def rec(P):
        while True:
            Q=[]
            for H in P:
                if len(H)==1:Q.append(H);continue
                g=defaultdict(list)
                for u in H:g[(A[u][u],)+tuple(sum(A[u][v] for v in F) for F in P)].append(u)
                Q.extend(g[k] for k in sorted(g))
            if len(Q)==len(P):break
            P=Q
        if len(P)==n:
            x=[h[0] for h in P];return bytes(A[u][v] for i,u in enumerate(x) for v in x[i:])
        _,i=min((len(H),i) for i,H in enumerate(P) if len(H)>1)
        return min(rec(P[:i]+[[v],[x for x in P[i] if x!=v]]+P[i+1:]) for v in P[i])
    return rec([list(range(n))])
def expand(n,kernels):
    res={}
    for E in kernels:
        for i,(u,v) in enumerate(E):
            F=E[:i]+E[i+1:]
            candidates=[F+[(u,n),(n,v),(n,n+1),(n+1,n+1)], F+[(u,n),(n,n+1),(n,n+1),(n+1,v)]]
            for j in range(i+1,len(E)):
                x,y=E[j];candidates.append(E[:i]+E[i+1:j]+E[j+1:]+[(u,n),(n,v),(x,n+1),(n+1,y),(n,n+1)])
            for H in candidates:
                h=key(n+2,H)
                if h not in res:res[h]=sorted(tuple(sorted(e)) for e in H)
    return list(res.values())
def decorate(n,E):
    bundles=sorted(Counter(E).items());G=nx.Graph()
    for (u,v),m in bundles:G.add_edge(u,v,m=m)
    bi={uv:i for i,(uv,m) in enumerate(bundles)}
    auto={tuple(bi[tuple(sorted((f[u],f[v])))] for (u,v),m in bundles) for f in nx.isomorphism.GraphMatcher(G,G,edge_match=lambda a,b:a["m"]==b["m"]).isomorphisms_iter()}
    opts=[[t for t in I.combinations_with_replacement(range(5),m) if sum(t)<=4 and (min(t)>=2 if u==v else t.count(0)<=1)] for (u,v),m in bundles]
    need=[0]*(len(opts)+1)
    for i in reversed(range(len(opts))):need[i]=need[i+1]+min((sum(t) for t in opts[i]),default=5)
    def dfs(i,left,L):
        if left<need[i]:return
        if i==len(opts):
            if left or any(tuple(L[j] for j in f)<L for f in auto):return
            pos=n;H=[]
            for ((u,v),m),tt in zip(bundles,L):
                for t in tt:
                    walk=[u]+list(range(pos,pos+t))+[v];pos+=t;H.extend(zip(walk,walk[1:]))
            yield H;return
        for t in opts[i]:
            if sum(t)<=left:yield from dfs(i+1,left-sum(t),L+(t,))
    yield from dfs(0,4,())
def minima(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in ans):ans.append(x)
    return ans
rel={};empty=[]
def add(n,H):
    B=np.zeros(868,np.uint8);lib.shore(n,len(H),np.asarray(H,np.int32),T,B)
    if not B.any():empty.append((n,H));return
    for i,row in enumerate(B[back]):
        x=enc(row)
        if x not in rel:rel[x]=(n,tuple(H),pi[i])
add(4,[(0,1),(1,2),(2,3),(3,0)])
kernels=[[(0,1)]*3,[(0,0),(0,1),(1,1)]]
for n in (2,4,6,8):
    for E in kernels:
        for H in decorate(n,E):add(n+4,H)
    if n<8:kernels=expand(n,kernels)
M=minima(rel);N=len(M);assert N==6384
types=sorted(set(map(canon,S)));rep=[idx[s] for s in types]
ty=np.array([types.index(canon(s)) for s in S])
groups=[np.flatnonzero(ty==i) for i in range(7)]
off=np.cumsum([0]+list(map(len,groups)),dtype=np.int32)
srt=np.concatenate(groups)
cell=[enc(np.array([types.index(w[:4])==i and types.index(canon(w[4:]))==j for w in W])) for i,j in I.product(range(7),repeat=2)]
E=minima(sum(1<<p for p,c in enumerate(cell) if c&m) for m in M)
def mul_table(b):
    B=[(b>>(7*i))&127 for i in range(7)]
    a=[0]*128
    for k in range(1,128):a[k]=a[k&(k-1)]|B[(k&-k).bit_length()-1]
    return a
def qprod(a,lookup):return sum(lookup[(a>>(7*i))&127]<<(7*i) for i in range(7))
def qtrans(x):return sum(((x>>(i*7+j))&1)<<(j*7+i) for i,j in I.product(range(7),repeat=2))
U=E;tables=[mul_table(b) for b in E]
while True:
    V=minima(U+[qprod(a,b) for a in U for b in tables])
    if set(V)==set(U):break
    U=V
print("minimum orbit-support generators:",len(E),"nonempty-word antichain:",len(U),
      "sizes:",dict(Counter(x.bit_count() for x in U)),"empty shores:",len(empty),flush=True)
assert 0 not in U
req=np.array([qtrans(x) for x in U],np.uint64)
order=np.array(sorted(range(49),key=lambda p:-sum((int(r)>>p)&1 for r in req)),np.int32)
def packrows(a):
    b=np.zeros(a.shape[:-1]+(24,),np.uint8);b[...,:18]=np.packbits(a,axis=-1,bitorder="little")
    return b.view(np.uint64)
R=np.empty((N,7,3),np.uint64);Col=np.empty((N,144,3),np.uint64)
colindex=O[:,srt].T
for k in range(0,N,64):
    x=np.stack([dec(y) for y in M[k:k+64]])
    R[k:k+len(x)]=packrows(x[:,O[rep]])
    Col[k:k+len(x)]=packrows(x[:,colindex])
# If AB contains orbit_i x orbit_j in FULL and a suffix has any entry
# of type j -> i, the ring closes with the identical labelled state.
# Every actual suffix has type support containing a member of U:
# orbit projections compose exactly, by transitivity at the middle seam.
bad=np.zeros((N,N),np.uint8);done=0
for lo in range(0,N,32):
    hi=min(lo+32,N)
    lib.screen(N,lo,hi,R,Col,off,len(req),req,order,bad[lo:hi])
    done=hi
    if time.monotonic()-start>235:break
print("pair products screened:",done*N,"of",N*N,"not certified for arbitrary nonempty suffix:",
      int(bad[:done].sum()),"seconds:",round(time.monotonic()-start,1),flush=True)

if done==N:
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    # bad[b,a] means the cyclically successive pair a,b needs more work.
    mat=csr_matrix(bad.T)
    nc,lab=connected_components(mat,directed=True,connection="strong")
    sz=np.bincount(lab);cyclic=(sz[lab]>1)|np.diag(bad).astype(bool)
    print("uncertified adjacency SCCs with cycles:",
          sorted(Counter(sz[i] for i in set(lab[cyclic])).items()),
          "vertices:",int(cyclic.sum()),"self-loops:",int(bad.trace()),flush=True)
    # A triple can fail only when all three of its ordered pairs were
    # unresolved. Check actual AB against transpose(C), not orbit diagonals.
    trans=np.array([oi[canon(w[4:]+w[:4])] for w in W])
    MT=[enc(dec(m)[trans]) for m in M]
    rr=np.array([types.index(w[:4]) for w in W]);cc=np.array([idx[w[4:]] for w in W])
    labels=np.flatnonzero(cyclic)
    triples=neg=0;example=None;complete=True;abtested=0
    for a in labels:
        incoming=bad[a].astype(bool)
        for b in np.flatnonzero(bad[:,a] & (lab==lab[a])):
            candidates=np.flatnonzero(bad[:,b]&incoming)
            # Retain exactly one rotation unless the smallest letter repeats.
            candidates=candidates[(a<=b)&(a<=candidates)]
            if not len(candidates):continue
            ab=enc((dec(M[a])[O[rep]]@dec(M[b])[O])[rr,cc]!=0);abtested+=1
            for c in candidates:
                if b==a and c<a:continue
                if c==a and b!=a:continue
                triples+=1
                if not (ab&MT[c]):
                    neg+=1
                    if example is None:example=[rel[M[j]] for j in (a,b,c)]
        if time.monotonic()-start>280:complete=False;break
    print("residual triple rotation classes tested:",triples,"pair products materialised:",abtested,
          "zero labelled diagonals:",neg,"complete:",complete,"first:",example,flush=True)
tmp.cleanup()
```
