```python
import ctypes as C, itertools as I, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
def canon(w):
    d = {}
    return tuple(d.setdefault(v,len(d)) for v in w)
S = [s for s in I.product(range(4),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
idx = {s:i for i,s in enumerate(S)}
oi = {}
O = np.array([[oi.setdefault(canon(s+t),len(oi)) for t in S] for s in S],np.int16)
W = list(oi)
def ends(w): return (w[1],w[3],w[4],w[6]),(w[0],w[2],w[5],w[7])
def word(p,e): return e[0],p[0],e[1],p[1],p[2],e[2],p[3],e[3]
def enc(b): return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def dec(x): return np.unpackbits(np.frombuffer(x.to_bytes(109,"little"),np.uint8),bitorder="little")[:868]
pi = list(I.permutations(range(4))); back = []
for f in pi:
    z = []
    for w in W:
        p,e = ends(w)
        z.append(oi[canon(word([p[j] for j in f],[e[j] for j in f]))])
    back.append(np.argsort(z))
back = np.array(back)
def oriented(b):
    return tuple(int.from_bytes(row.tobytes(),"little") for row in np.packbits(b[back],axis=1,bitorder="little"))
T = np.full(65536,-1,np.int32)
for i,s in enumerate(S):
    for j,t in enumerate(S):
        p,e=ends(s+t)
        T[sum(v<<(2*k) for k,v in enumerate(p+e))]=O[i,j]
src = r'''
#include <algorithm>
#include <cstring>
#include <cstdint>
#include <vector>
using namespace std; using U=uint64_t;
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
extern "C" void minimal(int ng,const U *X,const int *off,unsigned char *keep){
 vector<int> live;
 for(int g=0;g<ng;g++){
  const U*x=X+14*off[g];bool ok=true;
  for(int h:live){const U*y=X+14*h;int i=0;while(i<14&&!(y[i]&~x[i]))i++;if(i==14){ok=false;break;}}
  if(ok){keep[g]=1;for(int h=off[g];h<off[g+1];h++)live.push_back(h);}
 }
}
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
    for(int q=off[j];q<off[j+1];q++){const U *y=Col+3*(144*b+q);
     if(!((x[0]&y[0])|(x[1]&y[1])|(x[2]&y[2]))){f=false;break;}}
    if(f){full|=bit;hit=true;break;}partial|=bit;
   }
   if(!hit){robust=false;break;}
  }
  bad[(b-lo)*N+a]=!robust;
 }
}
extern "C" int zeros(int N,const U *A,const U *Bt,int cap,int *res){
 int n=0;
 for(int a=0;a<N;a++)for(int b=0;b<N;b++){
  int j=0;while(j<14 && !(A[14*a+j]&Bt[14*b+j]))j++;
  if(j==14){if(n<cap){res[2*n]=a;res[2*n+1]=b;}n++;}
 }
 return n;
}
'''
tmp = tempfile.TemporaryDirectory(); path = Path(tmp.name)
(path/"a.cpp").write_text(src)
subprocess.run(["g++","-shared","-fPIC","-O3","-march=native",str(path/"a.cpp"),"-o",str(path/"a.so")],check=True)
lib=C.CDLL(str(path/"a.so"))
def ptr(t):return np.ctypeslib.ndpointer(t,flags="C_CONTIGUOUS")
ip,bp,up=map(ptr,(np.int32,np.uint8,np.uint64)); ci=C.c_int
lib.shore.argtypes=[ci,ci,ip,ip,bp];lib.shore.restype=None
lib.minimal.argtypes=[ci,up,ip,bp];lib.minimal.restype=None
lib.screen.argtypes=[ci,ci,ci,up,up,ip,ci,up,ip,bp];lib.screen.restype=None
lib.zeros.argtypes=[ci,up,up,ci,ip];lib.zeros.restype=ci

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
            cand=[F+[(u,n),(n,v),(n,n+1),(n+1,n+1)], F+[(u,n),(n,n+1),(n,n+1),(n+1,v)]]
            for j in range(i+1,len(E)):
                x,y=E[j]
                cand.append(E[:i]+E[i+1:j]+E[j+1:]+[(u,n),(n,v),(x,n+1),(n+1,y),(n,n+1)])
            for H in cand:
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
def eqsolve(G):
    def v(i,j):
        i,j=sorted((i,j));return 1+j*(j-1)//2+i
    with Solver(name='g3') as sol:
        for a,b,c in I.combinations(range(len(G)),3):
            x,y,z=v(a,b),v(b,c),v(a,c)
            for i,j,k in ((x,y,z),(x,z,y),(y,z,x)):sol.add_clause([-i,-j,k])
        for a,b in G.edges:sol.add_clause([-v(a,b)])
        for u in G:
            if len(G[u])!=3:continue
            a,b,c=G[u];x,y,z=v(a,b),v(b,c),v(a,c)
            sol.add_clause([x,y,z]);sol.add_clause([-x,-y,-z])
        if not sol.solve():return None
        m=set(sol.get_model())
        ans=tuple(min([j]+[i for i in range(j) if v(i,j) in m]) for j in range(len(G)))
        assert all(ans[i]!=ans[j] for i,j in G.edges)
        assert all(len({ans[i] for i in G[u]})==2 for u in G if len(G[u])==3)
        return ans

F=nx.from_graph6_bytes(b"FFqbG"); assert eqsolve(F) is None
catalog={}; graphs=[]; empty=Counter(); empty_F=Counter()
def graph(n,H):
    G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(H);return G
def add(n,H):
    B=np.zeros(868,np.uint8);lib.shore(n,len(H),np.asarray(H,np.int32),T,B)
    if not B.any():
        empty[n]+=1;G=graph(n,H)
        if nx.isomorphism.GraphMatcher(G,F).subgraph_is_isomorphic():empty_F[n]+=1
        else: assert eqsolve(G) is None, ("four-empty shore feasible without boundary constraints",n,H)
        return
    o=oriented(B);x=min(o)
    if x not in catalog:catalog[x]=tuple(sorted(set(o)))
    graphs.append((n,bytes(I.chain.from_iterable(H)),enc(B)))
add(4,[(0,1),(1,2),(2,3),(3,0)])
kernels=[[(0,1)]*3,[(0,0),(0,1),(1,1)]]
for n in (2,4,6,8,10):
    ng=0
    for E0 in kernels:
        for H in decorate(n,E0):ng+=1;add(n+4,H)
    print("order/kernel count/shore count/empty/empty with F/cumulative relation orbits:",
          n+4,len(kernels),ng,empty[n+4],empty_F[n+4],len(catalog),"sec",round(time.monotonic()-start,1),flush=True)
    if n<10:kernels=expand(n,kernels)

def asblocks(xs):return np.frombuffer(b''.join(x.to_bytes(112,"little") for x in xs),dtype=np.uint64)
gs=sorted(catalog,key=lambda x:(x.bit_count(),x))
off0=np.cumsum([0]+[len(catalog[x]) for x in gs],dtype=np.int32)
keep=np.zeros(len(gs),np.uint8)
A=[y for x in gs for y in catalog[x]]
lib.minimal(len(gs),asblocks(A),off0,keep)
M=[y for x,k in zip(gs,keep) if k for y in catalog[x]];N=len(M)
print("distinct nonempty oriented/minimal/minimal modulo ports:",len(A),N,int(keep.sum()),flush=True)
types=sorted(set(map(canon,S)));rep=[idx[s] for s in types]
ty=np.array([types.index(canon(s)) for s in S]);groups=[np.flatnonzero(ty==i) for i in range(7)]
off=np.cumsum([0]+list(map(len,groups)),dtype=np.int32);srt=np.concatenate(groups)
cell=[enc(np.array([types.index(w[:4])==i and types.index(canon(w[4:]))==j for w in W])) for i,j in I.product(range(7),repeat=2)]
def minima(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in ans):ans.append(x)
    return ans
E=minima(sum(1<<p for p,c in enumerate(cell) if c&m) for m in M)
def mul_table(b):
    B=[(b>>(7*i))&127 for i in range(7)];a=[0]*128
    for k in range(1,128):a[k]=a[k&(k-1)]|B[(k&-k).bit_length()-1]
    return a
def qprod(a,b):return sum(b[(a>>(7*i))&127]<<(7*i) for i in range(7))
def qtrans(x):return sum(((x>>(i*7+j))&1)<<(j*7+i) for i,j in I.product(range(7),repeat=2))
U=E;tables=[mul_table(b) for b in E]
while True:
    V=minima(U+[qprod(a,b) for a in U for b in tables])
    if set(V)==set(U):break
    U=V
print("support generators/closure minima:",len(E),len(U),"minimum sizes",min(x.bit_count() for x in U),flush=True)
assert 0 not in U
req=np.array([qtrans(x) for x in U],np.uint64)
order=np.array(sorted(range(49),key=lambda p:-sum((int(r)>>p)&1 for r in req)),np.int32)
def packrows(a):
    b=np.zeros(a.shape[:-1]+(24,),np.uint8);b[...,:18]=np.packbits(a,axis=-1,bitorder="little")
    return b.view(np.uint64)
R=np.empty((N,7,3),np.uint64);Col=np.empty((N,144,3),np.uint64)
for k in range(0,N,64):
    x=np.stack([dec(y) for y in M[k:k+64]])
    R[k:k+len(x)]=packrows(x[:,O[rep]])
    Col[k:k+len(x)]=packrows(x[:,O[:,srt].T])
DG=nx.DiGraph()
for lo in range(0,N,64):
    hi=min(lo+64,N);bad=np.zeros((hi-lo,N),np.uint8)
    lib.screen(N,lo,hi,R,Col,off,len(req),req,order,bad)
    b,a=np.nonzero(bad)
    DG.add_edges_from(zip(a.tolist(),(b+lo).tolist()))
    if time.monotonic()-start>235:
        print("partial coverage:",hi*N,N*N,"residual edges",DG.number_of_edges(),flush=True)
        break
else:
    scc=[q for q in nx.strongly_connected_components(DG) if len(q)>1 or DG.has_edge(next(iter(q)),next(iter(q)))]
    pairs={(a,b) for q in scc for a,b in DG.subgraph(q).edges}
    succ=defaultdict(list)
    for a,b in pairs:succ[a].append(b)
    print("pair products/unresolved/cyclic unresolved/SCC sizes:",N*N,DG.number_of_edges(),len(pairs),sorted(map(len,scc)),flush=True)
    rr=np.array([types.index(w[:4]) for w in W]);cc=np.array([idx[w[4:]] for w in W])
    D=enc(np.isin(np.arange(868),np.diag(O)))
    def prod(a,b):
        v=dec(a)[O[rep]]@dec(b)[O]
        return enc(v[rr,cc]!=0)
    def robust(x):
        full=sum(1<<p for p,c in enumerate(cell) if c&x==c)
        return all(full&int(r) for r in req)
    front={(a,b):prod(M[a],M[b]) for a,b in pairs}
    assert not any(map(robust,front.values()))
    for length in range(3,10):
        nxt={};closed=neg=total=0;cache={}
        for w,v in front.items():
            for b in succ[w[-1]]:
                if w[1:]+(b,) not in front:continue
                if (v,b) not in cache:
                    x=prod(v,M[b]);cache[v,b]=x,robust(x)
                x,r=cache[v,b];total+=1
                if (b,w[0]) in pairs:
                    closed+=1
                    if not x&D:
                        neg+=1
                        if neg==1: print("failing word masks:",[hex(M[j]) for j in w+(b,)],flush=True)
                if not r:nxt[w+(b,)]=x
        print("length/overlaps/cyclic/zero labelled diagonals/nonrobust/distinct products:",
              length,total,closed,neg,len(nxt),len(cache),flush=True)
        front=nxt
        if not front or time.monotonic()-start>245:break

trans=np.array([oi[canon(w[4:]+w[:4])] for w in W])
def tr(x):return enc(dec(x)[trans])
mt=[tr(x) for x in M]
res=np.zeros((100000,2),np.int32)
nz=lib.zeros(N,asblocks(M),asblocks(mt),len(res),res)
assert nz<=len(res)
zfull=set()
for a,b in res[:nz]:
    X=[x for x in A if x&M[a]==M[a] and not x&mt[b]]
    Y=[y for y in A if y&M[b]==M[b] and not y&mt[a]]
    for x in X:
        xt=tr(x)
        zfull.update((x,y) for y in Y if not xt&y)
print("length-two zero pairs minimal/full:",nz,len(zfull),flush=True)
want={x for ab in zfull for x in ab};descs=defaultdict(list)
for n,H,r in graphs:
    for i,x in enumerate(oriented(dec(r))):
        if x in want:descs[x].append((n,H,i))
def ring(pieces):
    G=nx.Graph();ports=[]
    for n,H,i in pieces:
        off=len(G);g=graph(n,zip(H[::2],H[1::2]))
        G.add_edges_from((u+off,v+off) for u,v in g.edges)
        p=sorted(v+off for v in g if len(g[v])==2);ports.append([p[j] for j in pi[i]])
    for i,grp in enumerate(ports):G.add_edges_from(zip(grp[2:],ports[(i+1)%len(ports)][:2]))
    assert all(len(G[v])==3 for v in G)
    return G
orders=Counter();attempts=feasible=0;seen=set()
for x,y in zfull:
    for a,b in I.product(descs[x],descs[y]):
        G=ring([a,b]);attempts+=1;g6=nx.to_graph6_bytes(G,nodes=range(len(G)),header=False).strip()
        if g6 in seen:continue
        seen.add(g6);orders[len(G)]+=1
        w=eqsolve(G)
        if w is not None:
            feasible+=1;print("COUNTEREXAMPLE:",g6,w,"factor descriptions:",a,b,flush=True)
print("two-shore zero concrete pairs/distinct labelled graphs/orders/unrestricted witnesses:",
      attempts,len(seen),dict(orders),feasible,"sec",round(time.monotonic()-start,1),flush=True)
tmp.cleanup()
```
