```python
import ctypes as C, itertools as I, subprocess, tempfile, time
from pathlib import Path
from collections import defaultdict, Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

begin=time.monotonic()
def elapsed():return round(time.monotonic()-begin,1)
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
def oriented(x):
    return [int.from_bytes(b.tobytes(),"little") for b in np.packbits(dec(x)[back],axis=1,bitorder="little")]
T=np.full(65536,-1,np.int32)
for i,s in enumerate(S):
    for j,t in enumerate(S):
        p,e=ends(s+t);T[sum(v<<(2*k) for k,v in enumerate(p+e))]=O[i,j]
def asblocks(xs):return np.frombuffer(b''.join(x.to_bytes(112,"little") for x in xs),dtype=np.uint64).reshape(-1,14)
profiles=[]
for w in W:
    p,missing=ends(w)
    choices=[sorted(set(range(4))-{u,v}) for u,v in zip(p,missing)]
    profiles.append(sum(1<<j for j in {oi[canon(word(p,e))] for e in I.product(*choices)}))
P=asblocks(profiles)
src=r'''
#include <algorithm>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
using namespace std; using U=uint64_t;
using Part=vector<vector<int>>;
static int V[20][20],kn;
static string best;
static void ref(Part p){
 while(true){
  Part q;
  for(const auto& h:p){
   if(h.size()==1){q.push_back(h);continue;}
   vector<pair<U,int>> scores;
   for(int u:h){U s=V[u][u];for(const auto& z:p){int t=0;for(int v:z)t+=V[u][v];s=4*s+t;}scores.emplace_back(s,u);}
   sort(scores.begin(),scores.end());
   for(int i=0;i<(int)scores.size();i++){if(!i||scores[i].first!=scores[i-1].first)q.emplace_back();q.back().push_back(scores[i].second);}
  }
  if(q.size()==p.size())break;p.swap(q);
 }
 if((int)p.size()==kn){
  string k;for(int i=0;i<kn;i++)for(int j=i;j<kn;j++)k.push_back(V[p[i][0]][p[j][0]]);
  if(best.empty()||k<best)best=k;return;
 }
 int z=-1;for(int i=0;i<(int)p.size();i++)if(p[i].size()>1&&(z<0||p[i].size()<p[z].size()))z=i;
 for(int u:p[z]){Part q=p;auto &h=q[z];h.erase(find(h.begin(),h.end(),u));q.insert(q.begin()+z,vector<int>{u});ref(q);}
}
extern "C" void key(int n,int m,const unsigned char* edges,unsigned char*out){
 memset(V,0,sizeof V);kn=n;best.clear();for(int i=0;i<m;i++){int a=edges[2*i],b=edges[2*i+1];V[a][b]++;if(a!=b)V[b][a]++;}
 Part p(1);for(int i=0;i<n;i++)p[0].push_back(i);ref(p);memcpy(out,best.data(),best.size());
}
static int n,A[32][4],d[32],ord[32],pt[4],c[32],ck[32][32],nc[32];
static const int *T;static const U *prof;
static bool seen[868];static U mask[14];
static void go(int k,int used){
 if(k==n){
  int base=0;for(int j=0;j<4;j++){int u=pt[j],a=c[A[u][0]],b=c[A[u][1]],h=c[u];
   base|=(h<<(2*j))|((a==b?a:(h^a^b))<<(8+2*j));}
  int id=T[base];if(!seen[id]){seen[id]=true;for(int i=0;i<14;i++)mask[i]|=prof[14*id+i];}
  return;
 }
 int u=ord[k],forbid=0;for(int j=0;j<d[u];j++){int x=c[A[u][j]];if(x>=0)forbid|=1<<x;}
 for(int x=0;x<min(used+1,4);x++)if(!(forbid>>x&1)){
  c[u]=x;bool ok=true;for(int j=0;j<nc[k];j++){int *v=A[ck[k][j]],a=c[v[0]],b=c[v[1]],z=c[v[2]];
  if((a==b)+(a==z)+(b==z)!=1){ok=false;break;}}if(ok)go(k+1,max(used,x+1));}c[u]=-1;
}
using CB=void(*)(const U*,const unsigned char*,int);
static CB cb;
static void shore(int N,int m,const unsigned char* edges){
 n=N;memset(d,0,sizeof d);memset(nc,0,sizeof nc);memset(mask,0,sizeof mask);memset(seen,0,sizeof seen);
 for(int j=0;j<m;j++){int u=edges[2*j],v=edges[2*j+1];A[u][d[u]++]=v;A[v][d[v]++]=u;}
 int pos[32],np=0;fill(pos,pos+n,-1);fill(c,c+n,-1);
 for(int u=0;u<n;u++)if(d[u]==2)pt[np++]=u;
 for(int k=0;k<n;k++){int best=-1,score=-1;for(int u=0;u<n;u++)if(pos[u]<0){
 int s=d[u];for(int j=0;j<d[u];j++)s+=4*(pos[A[u][j]]>=0);if(s>score)best=u,score=s;}ord[k]=best;pos[best]=k;}
 for(int u=0;u<n;u++)if(d[u]==3){int k=max({pos[A[u][0]],pos[A[u][1]],pos[A[u][2]]});ck[k][nc[k]++]=u;}
 go(0,0);cb(mask,edges,2*m);
}
extern "C" void init(const int *t,const U *p,CB call){
 T=t;prof=p;cb=call;unsigned char square[]={0,1,1,2,2,3,3,0};shore(4,4,square);
}
static int N0,m0,na,L[32],need[32],low[32];static const unsigned char *ed;static const int *au;
static void gen(int i,int left){
 if(left<need[i])return;
 if(i==m0){
  if(left)return;
  for(int h=0;h<na;h++)for(int j=0;j<m0;j++){int x=L[au[h*m0+j]];if(x<L[j])return;if(x>L[j])break;}
  int k=0,next=N0;unsigned char edges[96];
  for(int j=0;j<m0;j++){int u=ed[2*j];for(int t=0;t<L[j];t++){edges[k++]=u;edges[k++]=next;u=next++;}
   edges[k++]=u;edges[k++]=ed[2*j+1];}
  shore(N0+4,k/2,edges);return;
 }
 int lo=low[i];if(i&&ed[2*i]==ed[2*i-2]&&ed[2*i+1]==ed[2*i-1])lo=max(lo,L[i-1]);
 for(int t=lo;t<=left-need[i+1];t++){L[i]=t;gen(i+1,left-t);}
}
extern "C" void decorate(int N,int m,const unsigned char* edges,int h,const int* aut){
 N0=N;m0=m;ed=edges;na=h;au=aut;need[m]=0;
 for(int i=m-1;i>=0;i--){
  low[i]=ed[2*i]==ed[2*i+1]?2:(i&&ed[2*i]==ed[2*i-2]&&ed[2*i+1]==ed[2*i-1]);
  need[i]=need[i+1]+low[i];
 }gen(0,4);
}
extern "C" void minimal(int ng,const U *X,const int *off,unsigned char *keep){
 vector<int> live;
 for(int g=0;g<ng;g++){const U*x=X+14*off[g];bool ok=true;
  for(int h:live){const U*y=X+14*h;int i=0;while(i<14&&!(y[i]&~x[i]))i++;if(i==14){ok=false;break;}}
  if(ok){keep[g]=1;for(int h=off[g];h<off[g+1];h++)live.push_back(h);}
 }
}
extern "C" void screen(int N,int lo,int hi,const U *R,const U *Col,
 const int *off,int nu,const U *req,const int *order,unsigned char *bad){
 for(int b=lo;b<hi;b++)for(int a=0;a<N;a++){U full=0,partial=0;bool robust=true;
  for(int z=0;z<nu;z++){if(req[z]&full)continue;U allowed=req[z]&~partial;bool hit=false;
   for(int k=0;k<49 && allowed;k++){int p=order[k];U bit=U(1)<<p;if(!(allowed&bit))continue;allowed^=bit;
    const U *x=R+3*(7*a+p/7);bool f=true;
    for(int q=off[p%7];q<off[p%7+1];q++){const U *y=Col+3*(144*b+q);
     if(!((x[0]&y[0])|(x[1]&y[1])|(x[2]&y[2]))){f=false;break;}}
    if(f){full|=bit;hit=true;break;}partial|=bit;
   }if(!hit){robust=false;break;}
  }bad[(b-lo)*N+a]=!robust;
 }
}
extern "C" int zeros(int N,const U *A,const U *Bt,int cap,int *res){
 int n=0;for(int a=0;a<N;a++)for(int b=0;b<N;b++){
  int j=0;while(j<14 && !(A[14*a+j]&Bt[14*b+j]))j++;
  if(j==14){if(n<cap){res[2*n]=a;res[2*n+1]=b;}n++;}}
 return n;
}
extern "C" int cand(int N,const U*A,const U*must,const U*avoid,int*res){
 int k=0;for(int j=0;j<N;j++){const U*x=A+14*j;int i=0;
 while(i<14&&!((x[i]&avoid[i])|(must[i]&~x[i])))i++;
 if(i==14)res[k++]=j;}return k;
}
'''
tmp=tempfile.TemporaryDirectory(); path=Path(tmp.name)
(path/"a.cpp").write_text(src)
subprocess.run(["g++","-shared","-fPIC","-O3","-march=native",str(path/"a.cpp"),"-o",str(path/"a.so")],check=True)
lib=C.CDLL(str(path/"a.so")); ci=C.c_int
def ptr(t):return np.ctypeslib.ndpointer(t,flags="C_CONTIGUOUS")
ip,bp,up=map(ptr,(np.int32,np.uint8,np.uint64));vp=C.c_void_p
CB=C.CFUNCTYPE(None,vp,vp,ci)
for name,types,ret in [
    ('key',[ci,ci,vp,vp],None),('init',[ip,up,CB],None),('decorate',[ci,ci,vp,ci,ip],None),
    ('minimal',[ci,up,ip,bp],None),('screen',[ci,ci,ci,up,up,ip,ci,up,ip,bp],None),
    ('zeros',[ci,up,up,ci,ip],ci),('cand',[ci,up,up,up,up,ip],ci)]:
    f=getattr(lib,name);f.argtypes=types;f.restype=ret
raw=defaultdict(list);counts=Counter()
@CB
def save(mask,ed,k):
    raw[int.from_bytes(C.string_at(mask,109),"little")].append(C.string_at(ed,k))
    counts[(k+4)//3]+=1
lib.init(T,P,save)
def flat(E):return bytes(I.chain.from_iterable(E))
def expand(n,kernels):
    res={};out=C.create_string_buffer((n+2)*(n+3)//2)
    for E in kernels:
        for i,(u,v) in enumerate(E):
            F=E[:i]+E[i+1:]
            cand=[F+[(u,n),(n,v),(n,n+1),(n+1,n+1)], F+[(u,n),(n,n+1),(n,n+1),(n+1,v)]]
            for j in range(i+1,len(E)):
                x,y=E[j]
                cand.append(E[:i]+E[i+1:j]+E[j+1:]+[(u,n),(n,v),(x,n+1),(n+1,y),(n,n+1)])
            for H in cand:
                lib.key(n+2,len(H),flat(H),out)
                if out.raw not in res:res[out.raw]=sorted(tuple(sorted(e)) for e in H)
    return list(res.values())
def decorate(n,E):
    bundles=sorted(Counter(E).items())
    if sum(2*m if u==v else m-1 for (u,v),m in bundles)>4:return
    G=nx.Graph()
    bi={};off=0
    for (u,v),m in bundles:G.add_edge(u,v,m=m);bi[u,v]=off;off+=m
    au=set()
    for f in nx.isomorphism.GraphMatcher(G,G,edge_match=lambda a,b:a["m"]==b["m"]).isomorphisms_iter():
        au.add(tuple(bi[tuple(sorted((f[u],f[v])))]+j for (u,v),m in bundles for j in range(m)))
    aut=np.array(sorted(au),np.int32);lib.decorate(n,len(E),flat(E),len(aut),aut)
kernels=[[(0,1)]*3,[(0,0),(0,1),(1,1)]]
for n in (2,4,6,8,10,12):
    for E in kernels:decorate(n,E)
    print("order/kernel count/shores/cumulative raw masks/sec:",n+4,len(kernels),counts[n+4],len(raw),elapsed(),flush=True)
    if n<12:kernels=expand(n,kernels)
assert [counts[k] for k in (4,6,8,10,12,14)]==[1,4,25,198,1892,21434]
def graph(ed):
    G=nx.Graph();G.add_nodes_from(range((len(ed)+4)//3));G.add_edges_from(zip(ed[::2],ed[1::2]))
    return G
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
empty=raw.pop(0,[])
assert all(eqsolve(graph(ed)) is None for ed in empty)
print("four-empty, all rejected without palette bound:",len(empty),flush=True)
todo=set(raw);gs=[]
while todo:
    m=todo.pop();o=oriented(m);gs.append(min(o));todo.difference_update(o)
gs.sort(key=lambda x:(x.bit_count(),x))
blocks=np.empty((24*len(gs),14),np.uint64);off0=[0]
for m in gs:
    zz=sorted(set(oriented(m)))
    blocks[off0[-1]:off0[-1]+len(zz)]=asblocks(zz);off0.append(off0[-1]+len(zz))
blocks=blocks[:off0[-1]];off0=np.array(off0,np.int32)
keep=np.zeros(len(gs),np.uint8);lib.minimal(len(gs),blocks,off0,keep)
def get(j):return int.from_bytes(blocks[j].tobytes(),"little")
M=[get(j) for h in np.flatnonzero(keep) for j in range(off0[h],off0[h+1])]
N=len(M);print("nonempty orbit/oriented/minimal orbit/minimal oriented:",len(gs),len(blocks),int(keep.sum()),N,"sec",elapsed(),flush=True)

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
for lo in range(0,N,96):
    hi=min(lo+96,N);bad=np.zeros((hi-lo,N),np.uint8)
    lib.screen(N,lo,hi,R,Col,off,len(req),req,order,bad)
    b,a=np.nonzero(bad)
    DG.add_edges_from(zip(a.tolist(),(b+lo).tolist()))
scc=[q for q in nx.strongly_connected_components(DG) if len(q)>1 or DG.has_edge(next(iter(q)),next(iter(q)))]
pairs={(a,b) for q in scc for a,b in DG.subgraph(q).edges}
succ=defaultdict(list)
for a,b in pairs:succ[a].append(b)
print("pair products/unresolved/cyclic unresolved/SCC sizes:",N*N,DG.number_of_edges(),len(pairs),sorted(map(len,scc)),"sec",elapsed(),flush=True)
rr=np.array([types.index(w[:4]) for w in W]);cc=np.array([idx[w[4:]] for w in W])
D=enc(np.isin(np.arange(868),np.diag(O)))
trans=np.array([oi[canon(w[4:]+w[:4])] for w in W])
def prod(a,b):
    v=dec(a)[O[rep]]@dec(b)[O]
    return enc(v[rr,cc]!=0)
def robust(x):
    full=sum(1<<p for p,c in enumerate(cell) if c&x==c)
    return all(full&int(r) for r in req)
def descriptions(m):
    return [(ed,i) for r in set(oriented(m)) if r in raw for i,x in enumerate(oriented(r)) if x==m for ed in raw[r]]
def ring(pieces):
    G=nx.Graph();ports=[]
    for ed,i in pieces:
        off=len(G);g=graph(ed);G.add_nodes_from(range(off,off+len(g)))
        G.add_edges_from((u+off,v+off) for u,v in g.edges)
        p=sorted(v+off for v in g if len(g[v])==2);ports.append([p[j] for j in pi[i]])
    for i,grp in enumerate(ports):G.add_edges_from(zip(grp[2:],ports[(i+1)%len(ports)][:2]))
    assert all(len(G[v])==3 for v in G)
    return G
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
                    if neg==1:
                        G=ring([descriptions(M[i])[0] for i in w+(b,)])
                        print("first zero graph/witness:",nx.to_graph6_bytes(G,header=False).strip(),eqsolve(G),flush=True)
            if not r:nxt[w+(b,)]=x
    print("length/overlaps/cyclic/zero labelled diagonals/nonrobust/distinct products:",
          length,total,closed,neg,len(nxt),len(cache),flush=True)
    front=nxt
    if not front or elapsed()>255:break
def tr(x):return enc(dec(x)[trans])
mt=[tr(x) for x in M]
res=np.zeros((100000,2),np.int32)
nz=lib.zeros(N,asblocks(M),asblocks(mt),len(res),res);assert nz<=len(res)
zfull=set();hits=np.empty(len(blocks),np.int32)
def cand(m,avoid):
    k=lib.cand(len(blocks),blocks,asblocks([m]),asblocks([avoid]),hits)
    return [get(j) for j in hits[:k]]
for a,b in res[:nz]:
    X=cand(M[a],mt[b]);Y=cand(M[b],mt[a])
    for x in X:
        xt=tr(x)
        zfull.update((x,y) for y in Y if not xt&y)
print("length-two zero pairs minimal/full:",nz,len(zfull),flush=True)
ds={m:descriptions(m) for ab in zfull for m in ab}
orders=Counter();attempts=feasible=0;seen=set()
for x,y in zfull:
    for a,b in I.product(ds[x],ds[y]):
        G=ring([a,b]);attempts+=1;h=tuple(sorted(tuple(sorted(e)) for e in G.edges))
        if h in seen:continue
        seen.add(h);orders[len(G)]+=1
        w=eqsolve(G)
        if w is not None:
            feasible+=1;print("COUNTEREXAMPLE:",nx.to_graph6_bytes(G,header=False).strip(),w,"factors:",a,b,flush=True)
print("two-shore zero concrete pairs/distinct labelled graphs/orders/unrestricted witnesses:",
      attempts,len(seen),dict(orders),feasible,"sec",elapsed(),flush=True)
found=False
for a in M[:80]:
    for b in M[:80]:
        x=prod(a,b)
        if not any(x&m==m for m in M):
            ds0=[descriptions(m)[0] for m in (a,b)]
            print("failed seed containment; factors (edges, port permutation):",
                  [(list(zip(ed[::2],ed[1::2])),pi[i]) for ed,i in ds0],
                  "orbit sizes:",[m.bit_count() for m in (a,b,x)],flush=True)
            found=True;break
    if found:break
tmp.cleanup()
```
