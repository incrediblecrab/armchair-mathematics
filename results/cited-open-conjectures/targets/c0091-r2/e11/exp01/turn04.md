```python
import itertools as it, time, ctypes as ct, subprocess, tempfile
from pathlib import Path
from collections import Counter, defaultdict
import numpy as np
import networkx as nx

start=time.monotonic()
def canon(w):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in w)
S=[w for w in it.product(range(4),repeat=4) if w[0]!=w[1] and w[2]!=w[3]]
si={w:i for i,w in enumerate(S)}
oi={}
O=np.array([[oi.setdefault(canon(s+t),len(oi)) for t in S] for s in S],np.int16)
W=list(oi)
def enc(B): return int.from_bytes(np.packbits(B,bitorder="little").tobytes(),"little")
def dec(x): return np.unpackbits(np.frombuffer(x.to_bytes(109,"little"),np.uint8),bitorder="little")[:868]
D=enc(np.isin(np.arange(868),np.diag(O)))
rep=sorted({si[canon(s)] for s in S})
rr=[rep.index(si[w[:4]]) for w in W]; cc=[si[w[4:]] for w in W]
def prod(a,b):
    v=dec(a)[O[rep]]@dec(b)[O]
    return enc(v[rr,cc]!=0)
def ends(w): return (w[1],w[3],w[4],w[6]),(w[0],w[2],w[5],w[7])
def word(p,e): return e[0],p[0],e[1],p[1],p[2],e[2],p[3],e[3]
perms=list(it.permutations(range(4)))
back=[]
for f in perms:
    dst=[]
    for w in W:
        p,e=ends(w)
        dst.append(oi[canon(word([p[j] for j in f],[e[j] for j in f]))])
    back.append(np.argsort(dst))
back=np.array(back)
tr=np.array([oi[canon(w[4:]+w[:4])] for w in W])
def transpose(x): return enc(dec(x)[tr])
tab=np.full(65536,-1,np.int32)
for i,s in enumerate(S):
    for j,t in enumerate(S):
        p,e=ends(s+t)
        tab[sum(v<<(2*k) for k,v in enumerate(p+e))]=O[i,j]
src=r'''
#include <algorithm>
#include <cstring>
using namespace std;
static int n,A[32][4],d[32],ord[32],pt[4],c[32],ck[32][32],nc[32],*T;
static unsigned char *B;
static void go(int k,int used){
 if(k==n){
  int base=0,E[4];
  for(int j=0;j<4;j++){
   int u=pt[j],a=c[A[u][0]],b=c[A[u][1]];
   base|=c[u]<<(2*j);
   E[j]=a==b?(15^(1<<a)^(1<<c[u])):((1<<a)|(1<<b));
  }
  for(int a=E[0];a;a&=a-1) for(int b=E[1];b;b&=b-1)
   for(int f=E[2];f;f&=f-1) for(int h=E[3];h;h&=h-1)
    B[T[base|(__builtin_ctz(a)<<8)|(__builtin_ctz(b)<<10)|(__builtin_ctz(f)<<12)|(__builtin_ctz(h)<<14)]]=1;
  return;
 }
 int u=ord[k],forbid=0;
 for(int j=0;j<d[u];j++){int x=c[A[u][j]];if(x>=0)forbid|=1<<x;}
 for(int x=0;x<min(used+1,4);x++)if(!(forbid>>x&1)){
  c[u]=x; bool ok=true;
  for(int j=0;j<nc[k];j++){
   int *v=A[ck[k][j]], a=c[v[0]],b=c[v[1]],z=c[v[2]];
   if((a==b)+(a==z)+(b==z)!=1){ok=false;break;}
  }
  if(ok)go(k+1,max(used,x+1));
 }
 c[u]=-1;
}
extern "C" void shore(int N,int m,int *edges,int *table,unsigned char *out){
 n=N;T=table;B=out;memset(d,0,sizeof d);memset(nc,0,sizeof nc);
 for(int j=0;j<m;j++){int u=edges[2*j],v=edges[2*j+1];A[u][d[u]++]=v;A[v][d[v]++]=u;}
 int pos[32],np=0;fill(pos,pos+n,-1);fill(c,c+n,-1);
 for(int u=0;u<n;u++)if(d[u]==2)pt[np++]=u;
 for(int k=0;k<n;k++){
  int best=-1,score=-1;
  for(int u=0;u<n;u++)if(pos[u]<0){
   int s=d[u]; for(int j=0;j<d[u];j++)s+=4*(pos[A[u][j]]>=0);
   if(s>score)best=u,score=s;
  }ord[k]=best;pos[best]=k;
 }
 for(int u=0;u<n;u++)if(d[u]==3){int k=max({pos[A[u][0]],pos[A[u][1]],pos[A[u][2]]});ck[k][nc[k]++]=u;}
 go(0,0);
}
'''
tmp=tempfile.TemporaryDirectory()
path=Path(tmp.name)
(path/"shore.cpp").write_text(src)
subprocess.run(["g++","-O3","-shared","-fPIC",str(path/"shore.cpp"),"-o",str(path/"shore.so")],check=True)
lib=ct.CDLL(str(path/"shore.so"))
ip=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
bp=np.ctypeslib.ndpointer(np.uint8,flags="C_CONTIGUOUS")
lib.shore.argtypes=[ct.c_int,ct.c_int,ip,ip,bp];lib.shore.restype=None
def shore(n,E):
    b=np.zeros(868,np.uint8)
    lib.shore(n,len(E),np.asarray(E,np.int32),tab,b)
    return b

# A kernel is a connected cubic multigraph, with loops allowed. Canonical
# vertex labelling by equitable refinement and exhaustive individualisation.
def key(n,E):
    A=[[0]*n for _ in range(n)]
    for u,v in E:
        A[u][v]+=1
        if u!=v: A[v][u]+=1
    def rec(P):
        while 1:
            Q=[]
            for C in P:
                if len(C)==1: Q.append(C);continue
                g=defaultdict(list)
                for u in C: g[(A[u][u],)+tuple(sum(A[u][v] for v in H) for H in P)].append(u)
                Q.extend(g[k] for k in sorted(g))
            if len(Q)==len(P): break
            P=Q
        if len(P)==n:
            x=[h[0] for h in P]
            return bytes(A[u][v] for i,u in enumerate(x) for v in x[i:])
        _,i=min((len(C),i) for i,C in enumerate(P) if len(C)>1)
        return min(rec(P[:i]+[[v],[x for x in P[i] if x!=v]]+P[i+1:]) for v in P[i])
    return rec([list(range(n))])
def expand(n,kernels):
    res={}
    for E in kernels:
        for i,(u,v) in enumerate(E):
            F=E[:i]+E[i+1:]
            candidates=[F+[(u,n),(n,v),(n,n+1),(n+1,n+1)],
                        F+[(u,n),(n,n+1),(n,n+1),(n+1,v)]]
            for j in range(i+1,len(E)):
                x,y=E[j]
                candidates.append(E[:i]+E[i+1:j]+E[j+1:]+[(u,n),(n,v),(x,n+1),(n+1,y),(n,n+1)])
            for H in candidates:
                h=key(n+2,H)
                if h not in res: res[h]=sorted(tuple(sorted(e)) for e in H)
    return list(res.values())
def decorate(n,E):
    bundles=sorted(Counter(E).items())
    G=nx.Graph()
    for (u,v),m in bundles:G.add_edge(u,v,m=m)
    def em(a,b):return a["m"]==b["m"]
    auto=[]
    bi={uv:i for i,(uv,m) in enumerate(bundles)}
    for f in nx.isomorphism.GraphMatcher(G,G,edge_match=em).isomorphisms_iter():
        auto.append(tuple(bi[tuple(sorted((f[u],f[v])))] for (u,v),m in bundles))
    auto=set(auto)
    opts=[]
    for (u,v),m in bundles:
        opts.append([t for t in it.combinations_with_replacement(range(5),m)
                     if sum(t)<=4 and (min(t)>=2 if u==v else t.count(0)<=1)])
    need=[0]*(len(opts)+1)
    for i in reversed(range(len(opts))):
        need[i]=need[i+1]+min((sum(t) for t in opts[i]),default=5)
    def dfs(i,left,L):
        if left<need[i]:return
        if i==len(opts):
            if left:return
            d=tuple(L)
            if any(tuple(d[j] for j in f)<d for f in auto):return
            pos=n; H=[]
            for ((u,v),m),tt in zip(bundles,L):
                for t in tt:
                    walk=[u]+list(range(pos,pos+t))+[v];pos+=t
                    H.extend(zip(walk,walk[1:]))
            yield H
            return
        for t in opts[i]:
            if sum(t)<=left:yield from dfs(i+1,left-sum(t),L+[t])
    yield from dfs(0,4,[])
def minima(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in ans):ans.append(x)
    return ans
rel={}
def add(n,H):
    B=shore(n,H)
    for i,row in enumerate(B[back]):
        x=enc(row)
        if x not in rel:rel[x]=(n,tuple(H),perms[i])
    return bool(B.any())
add(4,[(0,1),(1,2),(2,3),(3,0)])
kernels=[[(0,1)]*3,[(0,0),(0,1),(1,1)]]
for n in (2,4,6,8):
    count=bad=0
    for E in kernels:
        for H in decorate(n,E):
            count+=1;bad+=not add(n+4,H)
    M=minima(x for x in rel if x)
    print("order",n+4,"kernels",len(kernels),"shores",count,"4-empty",bad,
          "cumulative oriented/minimal",len(rel),len(M),"elapsed",round(time.monotonic()-start,1),flush=True)
    if n<8:kernels=expand(n,kernels)
print("minimal size histogram",sorted(Counter(x.bit_count() for x in M).items()),flush=True)
# Exhaust triples of the smallest relations first; if stopped, report coverage.
M.sort(key=lambda x:(x.bit_count(),x))
Ts=[transpose(x) for x in M]
pairs=tripneg=pairneg=miss=0
first=None
for a in M:
    for b in M:
        ab=prod(a,b)
        pairs+=1;pairneg+=not bool(ab&D)
        miss+=not any((c&ab)==c for c in M)
        inds=[i for i,t in enumerate(Ts) if not (ab&t)]
        if inds and first is None:first=(rel[a],rel[b],rel[M[inds[0]]])
        tripneg+=len(inds)
    if time.monotonic()-start>270:break
print("ordered minimal pair products",pairs,"of",len(M)**2,"pair/triple zero diagonals",pairneg,tripneg,
      "triples checked",pairs*len(M),"products containing no seed",miss,"first failing triple",first,flush=True)
tmp.cleanup()
```
