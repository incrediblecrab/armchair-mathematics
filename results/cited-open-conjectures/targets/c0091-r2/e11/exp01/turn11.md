```python
import ctypes as C, itertools as I, subprocess, tempfile, time, hashlib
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
// Fast path: all required entries of any one of the first three seeds.
// Slow path: materialise the exact orbit bitmask and test all minimal seeds.
extern "C" int check(int N,int lo,int hi,const U *R,const U *Col,
 const int* ij,const U* M,const int* small,const int* off,int* misses,int cap){
 int fail=0;
 for(int b=lo;b<hi;b++){
  const U*y=Col+b*144*3;
  for(int a=0;a<N;a++){
   const U*x=R+a*7*3;
   auto hit=[&](int j){int i=ij[j];const U*r=x+3*(i/144),*c=y+3*(i%144);
    return (r[0]&c[0])|(r[1]&c[1])|(r[2]&c[2]);};
   bool pass=false;
   for(int k=0;k<3;k++){
    int j=off[k];while(j<off[k+1]&&hit(small[j]))j++;
    if(j==off[k+1]){pass=true;break;}
   }
   if(pass)continue;
   U mask[14]={};for(int j=0;j<868;j++)if(hit(j))mask[j>>6]|=U(1)<<(j&63);
   for(int k=3;k<N;k++){const U*m=M+14*k;int j=0;
    while(j<14 && !(m[j]&~mask[j]))j++;
    if(j==14){pass=true;break;}
   }
   if(!pass){if(fail<cap){misses[2*fail]=a;misses[2*fail+1]=b;}fail++;}
  }
 }
 return fail;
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
                       ('minimal',[ci,up,ip,bp],None),('check',[ci,ci,ci,up,up,ip,up,ip,ip,ip,ci],ci)]:
    f=getattr(lib,name);f.argtypes=types;f.restype=ret
raw={};counts=Counter()
@CB
def save(mask,ed,k):
    x=int.from_bytes(C.string_at(mask,109),"little")
    if x not in raw:raw[x]=C.string_at(ed,k)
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
    G=nx.Graph();bi={};off=0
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
raw.pop(0)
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
M=sorted((int.from_bytes(A[j].tobytes(),"little") for h in np.flatnonzero(keep) for j in range(off[h],off[h+1])),
         key=lambda x:(x.bit_count(),x))
N=len(M);assert N==7116 and len(A)==563239
MB=blocks(M)
print("minimal sorted (bit count, integer) 112-byte little-endian SHA256:",hashlib.sha256(MB.tobytes()).hexdigest(),flush=True)
types=sorted(set(map(canon,S)));rep=[idx[s] for s in types]
rr=np.array([types.index(w[:4]) for w in W]);cc=np.array([idx[w[4:]] for w in W])
ij=(rr*144+cc).astype(np.int32)
def packrows(a):
    b=np.zeros(a.shape[:-1]+(24,),np.uint8);b[...,:18]=np.packbits(a,axis=-1,bitorder="little")
    return b.view(np.uint64)
R=np.empty((N,7,3),np.uint64);Col=np.empty((N,144,3),np.uint64)
for k in range(0,N,64):
    x=np.stack([dec(y) for y in M[k:k+64]])
    R[k:k+len(x)]=packrows(x[:,O[rep]])
    Col[k:k+len(x)]=packrows(x[:,O.T])
small=[];of=[0]
for m in M[:3]:
    small.extend(np.flatnonzero(dec(m)));of.append(len(small))
small=np.array(small,np.int32);of=np.array(of,np.int32)
def describe(m):
    candidates=[]
    for r in set(oriented(m))&raw.keys():
        ed=raw[r];edges=list(zip(ed[::2],ed[1::2]))
        g=nx.Graph(edges);ps=sorted(v for v in g if len(g[v])==2)
        for k,rk in enumerate(oriented(r)):
            if rk==m:candidates.append((len(ed),edges,[ps[i] for i in pi[k]]))
    return min(candidates)[1:]
bad=np.zeros((100,2),np.int32)
fail=done=0
for lo in range(0,N,32):
    hi=min(lo+32,N)
    z=lib.check(N,lo,hi,R,Col,ij,MB,small,of,bad,len(bad))
    if z and not fail:
        a,b=map(int,bad[0])
        full=(dec(M[a])[O].astype(np.int16)@dec(M[b])[O].astype(np.int16))>0
        ab=enc(full[np.array(rep)[rr],cc])
        assert all(m&ab!=m for m in M)
        print("first failed containment, actual (edges, ordered port vertices):",describe(M[a]),describe(M[b]),
              "orbit sizes:",[m.bit_count() for m in (M[a],M[b],ab)],
              "labelled product entries/diagonal:",int(full.sum()),int(np.trace(full)),flush=True)
    fail+=z;done=hi
    if time.monotonic()-start>270:break
print("exact containment tests/products not containing a nonempty seed/total targets:",
      done*N,fail,N*N,"seconds:",round(time.monotonic()-start,1),flush=True)
tmp.cleanup()
```
