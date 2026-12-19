```python
import itertools as I, time, ctypes as C, subprocess, tempfile
from pathlib import Path
from collections import defaultdict, Counter
import networkx as nx
import numpy as np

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
using namespace std;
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
'''
tmp=tempfile.TemporaryDirectory();path=Path(tmp.name)
(path/"s.cpp").write_text(src);subprocess.run(["g++","-shared","-fPIC","-O3",str(path/"s.cpp"),"-o",str(path/"s.so")],check=True)
lib=C.CDLL(str(path/"s.so"))
ip=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS");bp=np.ctypeslib.ndpointer(np.uint8,flags="C_CONTIGUOUS")
lib.shore.argtypes=[C.c_int,C.c_int,ip,ip,bp];lib.shore.restype=None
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
rel={}
def add(n,H):
    B=np.zeros(868,np.uint8);lib.shore(n,len(H),np.asarray(H,np.int32),T,B)
    for i,row in enumerate(B[back]):
        x=enc(row)
        if x and x not in rel:rel[x]=(n,tuple(H),pi[i])
add(4,[(0,1),(1,2),(2,3),(3,0)])
kernels=[[(0,1)]*3,[(0,0),(0,1),(1,1)]]
for n in (2,4,6,8):
    for E in kernels:
        for H in decorate(n,E):add(n+4,H)
    if n<8:kernels=expand(n,kernels)
M=minima(rel);assert len(M)==6384
types=sorted(set(map(canon,S)))
kt={s:i for i,s in enumerate(types)}
L=np.array([kt[canon(w[:4])] for w in W]);R=np.array([kt[canon(w[4:])] for w in W])
print("state orbits",types,flush=True)
rep=[idx[s] for s in types]
rr=[kt[w[:4]] for w in W];cc=[idx[w[4:]] for w in W]
def prod(a,b):
    v=dec(a)[O[rep]]@dec(b)[O]
    return enc(v[rr,cc]!=0)
D=enc(np.isin(np.arange(868),np.diag(O)))
trans=[oi[canon(w[4:]+w[:4])] for w in W]
def tr(x):return enc(dec(x)[trans])
# Try restricting *every* seam to the same union of colour orbits.
su=[]
for t in range(1,128):
    mask=enc((((t>>L)&1)*((t>>R)&1)).astype(np.uint8))
    B={m&mask for m in M}
    if 0 not in B:su.append((len(B),t,mask))
print("nonempty projections",len(su),"fewest distinct:",[(k,t) for k,t,_ in sorted(su)[:20]],flush=True)
for k,t,mask in sorted(su)[:16]:
    B=minima(m&mask for m in M)
    fail=None;tested=0
    for a in B[:25]:
        for b in B[:25]:
            ab=prod(a,b)
            c=next((c for c in B if not (ab&tr(c))),None)
            tested+=1
            if c is not None:fail=tuple(v.bit_count() for v in (a,b,c));break
        if fail:break
    print("projection",t,"minima",len(B),"sparse triple witness sizes",fail,"pairs tried",tested,flush=True)
# Coarse certificates for unrestricted alphabet, by intersections of groups.
# Start clustering with each geometric shore represented by a minimal relation,
# but choose groups by containment of just a sparse, deterministic subrelation.
# Test whether most seeds dominate one of the cells of a small partition.
def experiment_cells(M):
    cells=[enc((L==i)&(R==j)) for i in range(7) for j in range(7)]
    full=[c for c in cells if all(m&c!=0 for m in M)]
    covered=lambda F:sum(any((m&c)==c for c in F) for m in M)
    print("full cell sizes",sorted(Counter(c.bit_count() for c in cells).items()),
          "seeds containing a full cell",covered(cells),"cells always met",len(full))
    # Count distinct inclusion-minimal nonempty rows for each fixed source state.
    dmat=np.stack([dec(x) for x in M])
    for s in rep:
        rows={enc(r) for r in dmat[:,O[s]]}
        mn=minima(r for r in rows if r)
        print("row",S[s],"some zero",0 in rows,"distinct",len(rows),"nonempty minimal",len(mn),
              "size histogram",dict(Counter(x.bit_count() for x in mn)))
experiment_cells(M)
tmp.cleanup()
```
