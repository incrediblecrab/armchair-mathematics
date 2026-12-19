```python
import ctypes as C, itertools as I, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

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
def oriented(x):
    return [int.from_bytes(b.tobytes(),"little") for b in np.packbits(dec(x)[back],axis=1,bitorder="little")]
T=np.full(65536,-1,np.int32)
for i,s in enumerate(S):
    for j,t in enumerate(S):
        p,e=ends(s+t);T[sum(v<<(2*k) for k,v in enumerate(p+e))]=O[i,j]
def blocks(xs):return np.frombuffer(b''.join(x.to_bytes(112,"little") for x in xs),dtype=np.uint64).reshape(-1,14)
profiles=[]
for w in W:
    p,missing=ends(w)
    choices=[sorted(set(range(4))-{u,v}) for u,v in zip(p,missing)]
    profiles.append(sum(1<<j for j in {oi[canon(word(p,e))] for e in I.product(*choices)}))
P=blocks(profiles)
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
for name,types,ret in [('key',[ci,ci,vp,vp],None),('init',[ip,up,CB],None),('decorate',[ci,ci,vp,ci,ip],None),
                       ('minimal',[ci,up,ip,bp],None),('zeros',[ci,up,up,ci,ip],ci),('cand',[ci,up,up,up,ip],ci)]:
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
    if n<12:kernels=expand(n,kernels)
assert sum(counts.values())==304409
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
empty=raw.pop(0)
assert len(empty)==294 and all(eqsolve(graph(ed)) is None for ed in empty)
todo=set(raw);gs=[]
while todo:
    m=todo.pop();o=oriented(m);gs.append(min(o));todo.difference_update(o)
gs.sort(key=lambda x:(x.bit_count(),x))
A=np.empty((24*len(gs),14),np.uint64);off=[0]
for m in gs:
    zz=sorted(set(oriented(m)))
    A[off[-1]:off[-1]+len(zz)]=blocks(zz);off.append(off[-1]+len(zz))
A=A[:off[-1]];off=np.array(off,np.int32)
keep=np.zeros(len(gs),np.uint8);lib.minimal(len(gs),A,off,keep)
def get(j):return int.from_bytes(A[j].tobytes(),"little")
M=[get(j) for h in np.flatnonzero(keep) for j in range(off[h],off[h+1])]
assert len(M)==7116 and len(A)==563239
trans=np.array([oi[canon(w[4:]+w[:4])] for w in W])
def tr(x):return enc(dec(x)[trans])
mt=[tr(x) for x in M]
res=np.zeros((100000,2),np.int32)
nz=lib.zeros(len(M),blocks(M),blocks(mt),len(res),res);assert nz<=len(res)
zfull=set();hits=np.empty(len(A),np.int32)
def cand(m,avoid):
    k=lib.cand(len(A),A,blocks([m]),blocks([avoid]),hits)
    return [get(j) for j in hits[:k]]
for a,b in res[:nz]:
    X=cand(M[a],mt[b]);Y=cand(M[b],mt[a])
    for x in X:
        xt=tr(x)
        zfull.update((x,y) for y in Y if not xt&y)
print("zero length-two pairs minimal/all:",nz,len(zfull),"of",len(M)**2,len(A)**2,flush=True)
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
ds={m:descriptions(m) for ab in zfull for m in ab}
seen=set();iso=[];attempts=0
for x,y in zfull:
    for a,b in I.product(ds[x],ds[y]):
        G=ring([a,b]);attempts+=1;h=tuple(sorted(tuple(sorted(e)) for e in G.edges))
        if h in seen:continue
        seen.add(h)
        w=eqsolve(G)
        if w is not None:print("COUNTEREXAMPLE:",h,w,"factors:",a,b,flush=True)
        assert w is None
        if not any(nx.is_isomorphic(G,F) for F in iso):iso.append(G)
print("zero concrete pair choices/labelled graphs/isomorphism classes:",attempts,len(seen),len(iso))
def partition_counts(G):
    c=[-1]*len(G);hist=Counter()
    def dfs(i,k):
        if i==len(c):
            hist[sum(len({c[t] for t in G[v]})==2 for v in G)]+=1;return
        for s in range(k+1):
            if all(c[v]!=s for v in G[i]):
                c[i]=s;dfs(i+1,max(k,s+1));c[i]=-1
    dfs(0,0)
    return sorted(hist.items())
for G in iso:
    print("order/edges/proper partitions by number of satisfied neighbourhoods:",len(G),sorted(tuple(sorted(e)) for e in G.edges),partition_counts(G),flush=True)

# Check the optional one-shore interpretation as well, excluding nonsimple closures.
matches=[(1,0,3,2),(2,3,0,1),(3,2,1,0)]
dm=[sum(1<<j for j,w in enumerate(W) if ends(w)[1]==tuple(ends(w)[0][k] for k in f)) for f in matches]
one=Counter()
for r,eds in raw.items():
    for k,f in enumerate(matches):
        if r&dm[k]:continue
        for ed in eds:
            G=graph(ed);p=[u for u in G if len(G[u])==2]
            extra=[(p[i],p[f[i]]) for i in range(4) if i<f[i]]
            if any(G.has_edge(u,v) for u,v in extra):continue
            G.add_edges_from(extra);one[len(G)]+=1
            w=eqsolve(G)
            if w is not None:print("COUNTEREXAMPLE:",sorted(G.edges),w,flush=True)
            assert w is None
print("simple failing one-shore matchings from nonempty seeds, all unrestricted UNSAT:",dict(sorted(one.items())),flush=True)

# Independently enumerate the two small factors exhibiting failure of seed containment.
def brute(H,f):
    G=nx.Graph(H);n=len(G);ports=sorted(v for v in G if len(G[v])==2)
    p=[ports[j] for j in f];b=0
    for c in I.product(range(4),repeat=n):
        if c!=canon(c) or any(c[u]==c[v] for u,v in H):continue
        if any(len({c[u] for u in G[v]})!=2 for v in G if v not in p):continue
        pp=[c[v] for v in p]
        ext=[[e for e in range(4) if e!=c[v] and len({c[u] for u in G[v]}|{e})==2] for v in p]
        for e in I.product(*ext):b|=1<<oi[canon(word(pp,e))]
    return b
a=brute([(0,1),(0,2),(0,3),(1,2),(1,5),(3,4),(4,5)],(0,1,3,2))
b=brute([(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,7),(4,5),(5,6),(6,7)],(1,2,3,0))
v=dec(a)[O]@dec(b)[O]
ab=enc(np.array([v[idx[w[:4]],idx[w[4:]]]!=0 for w in W]))
print("shortcut example minimal factors/orbit sizes/contained minimal seeds:",a in M,b in M,
      [m.bit_count() for m in (a,b,ab)],sum((ab&m)==m for m in M))
print("ordered minimal triples covered by preceding all-length test:",len(M)**3,"elapsed",round(time.monotonic()-start,1),flush=True)
tmp.cleanup()
```
