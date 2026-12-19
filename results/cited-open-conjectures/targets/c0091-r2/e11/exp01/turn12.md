```python
# Close the four exceptional pair products under *all* port orders, not
# just the original left/right split. This also tests larger composite shores.
import ctypes as C, itertools as I, subprocess, tempfile, hashlib, time
from pathlib import Path
from collections import Counter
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
    p,h=ends(w)
    choices=[sorted(set(range(4))-{u,v}) for u,v in zip(p,h)]
    profiles.append(sum(1<<j for j in {oi[canon(word(p,e))] for e in I.product(*choices)}))
P=blocks(profiles)
src=r'''
#include <algorithm>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
using namespace std;using U=uint64_t;using Part=vector<vector<int>>;
static int V[20][20],kn;
static string best;
static void ref(Part p){
 while(true){Part q;for(const auto&h:p){
  if(h.size()==1){q.push_back(h);continue;}vector<pair<U,int>> s;
  for(int u:h){U t=V[u][u];for(const auto&z:p){int a=0;for(int v:z)a+=V[u][v];t=4*t+a;}s.emplace_back(t,u);}
  sort(s.begin(),s.end());for(int i=0;i<(int)s.size();i++){if(!i||s[i].first!=s[i-1].first)q.emplace_back();q.back().push_back(s[i].second);}
 }if(q.size()==p.size())break;p.swap(q);}
 if((int)p.size()==kn){string s;for(int i=0;i<kn;i++)for(int j=i;j<kn;j++)s.push_back(V[p[i][0]][p[j][0]]);
 if(best.empty()||s<best)best=s;return;}
 int z=-1;for(int i=0;i<(int)p.size();i++)if(p[i].size()>1&&(z<0||p[i].size()<p[z].size()))z=i;
 for(int u:p[z]){Part q=p;auto&h=q[z];h.erase(find(h.begin(),h.end(),u));q.insert(q.begin()+z,vector<int>{u});ref(q);}
}
extern "C" void key(int n,int m,const unsigned char*e,unsigned char*out){
 memset(V,0,sizeof V);kn=n;best.clear();for(int i=0;i<m;i++){int a=e[2*i],b=e[2*i+1];V[a][b]++;if(a!=b)V[b][a]++;}
 Part p(1);for(int i=0;i<n;i++)p[0].push_back(i);ref(p);memcpy(out,best.data(),best.size());
}
static int n,A[32][4],d[32],ord[32],pt[4],c[32],ck[32][32],nc[32];
static const int*T;static const U*prof;static bool seen[868];static U mask[14];
static void go(int k,int used){
 if(k==n){int base=0;for(int j=0;j<4;j++){int u=pt[j],a=c[A[u][0]],b=c[A[u][1]],h=c[u];
 base|=(h<<(2*j))|((a==b?a:(h^a^b))<<(8+2*j));}int id=T[base];
 if(!seen[id]){seen[id]=true;for(int i=0;i<14;i++)mask[i]|=prof[14*id+i];}return;}
 int u=ord[k],forbid=0;for(int j=0;j<d[u];j++){int x=c[A[u][j]];if(x>=0)forbid|=1<<x;}
 for(int x=0;x<min(used+1,4);x++)if(!(forbid>>x&1)){
 c[u]=x;bool ok=true;for(int j=0;j<nc[k];j++){int*v=A[ck[k][j]],a=c[v[0]],b=c[v[1]],z=c[v[2]];
 if((a==b)+(a==z)+(b==z)!=1){ok=false;break;}}if(ok)go(k+1,max(used,x+1));}c[u]=-1;
}
using CB=void(*)(const U*,const unsigned char*,int);static CB cb;
static void shore(int N,int m,const unsigned char*edges){
 n=N;memset(d,0,sizeof d);memset(nc,0,sizeof nc);memset(mask,0,sizeof mask);memset(seen,0,sizeof seen);
 for(int j=0;j<m;j++){int u=edges[2*j],v=edges[2*j+1];A[u][d[u]++]=v;A[v][d[v]++]=u;}
 int pos[32],np=0;fill(pos,pos+n,-1);fill(c,c+n,-1);
 for(int u=0;u<n;u++)if(d[u]==2)pt[np++]=u;
 for(int k=0;k<n;k++){int best=-1,score=-1;for(int u=0;u<n;u++)if(pos[u]<0){
 int s=d[u];for(int j=0;j<d[u];j++)s+=4*(pos[A[u][j]]>=0);if(s>score)best=u,score=s;}ord[k]=best;pos[best]=k;}
 for(int u=0;u<n;u++)if(d[u]==3){int k=max({pos[A[u][0]],pos[A[u][1]],pos[A[u][2]]});ck[k][nc[k]++]=u;}go(0,0);cb(mask,edges,2*m);
}
extern "C" void init(const int*t,const U*p,CB call){T=t;prof=p;cb=call;unsigned char square[]={0,1,1,2,2,3,3,0};shore(4,4,square);}
static int N0,m0,na,L[32],need[32],low[32];static const unsigned char*ed;static const int*au;
static void gen(int i,int left){
 if(left<need[i])return;if(i==m0){if(left)return;
 for(int h=0;h<na;h++)for(int j=0;j<m0;j++){int x=L[au[h*m0+j]];if(x<L[j])return;if(x>L[j])break;}
 int k=0,next=N0;unsigned char e[96];for(int j=0;j<m0;j++){int u=ed[2*j];for(int t=0;t<L[j];t++){e[k++]=u;e[k++]=next;u=next++;}
 e[k++]=u;e[k++]=ed[2*j+1];}shore(N0+4,k/2,e);return;}
 int lo=low[i];if(i&&ed[2*i]==ed[2*i-2]&&ed[2*i+1]==ed[2*i-1])lo=max(lo,L[i-1]);
 for(int t=lo;t<=left-need[i+1];t++){L[i]=t;gen(i+1,left-t);}
}
extern "C" void decorate(int N,int m,const unsigned char*edges,int h,const int*aut){
 N0=N;m0=m;ed=edges;na=h;au=aut;need[m]=0;
 for(int i=m-1;i>=0;i--){low[i]=ed[2*i]==ed[2*i+1]?2:(i&&ed[2*i]==ed[2*i-2]&&ed[2*i+1]==ed[2*i-1]);need[i]=need[i+1]+low[i];}gen(0,4);
}
extern "C" void minimal(int ng,const U*X,const int*off,unsigned char*keep){
 vector<int>live;for(int g=0;g<ng;g++){const U*x=X+14*off[g];bool ok=true;
 for(int h:live){const U*y=X+14*h;int i=0;while(i<14&&!(y[i]&~x[i]))i++;if(i==14){ok=false;break;}}
 if(ok){keep[g]=1;for(int h=off[g];h<off[g+1];h++)live.push_back(h);}}
}
extern "C" int check(int N,int la,int ha,int lb,int hb,const U*R,const U*Col,const int*ij,const U*M,
 const int*sm,const int*so,int*miss,int cap){
 int fail=0;for(int b=lb;b<hb;b++){const U*y=Col+b*144*3;
 for(int a=la;a<ha;a++){const U*x=R+a*7*3;
 auto hit=[&](int j){int i=ij[j];const U*r=x+3*(i/144),*c=y+3*(i%144);return (r[0]&c[0])|(r[1]&c[1])|(r[2]&c[2]);};
 int k;for(k=0;k<3;k++){int j=so[k];while(j<so[k+1]&&hit(sm[j]))j++;if(j==so[k+1])break;}
 if(k<3)continue;
 U mask[14]={};for(int j=0;j<868;j++)if(hit(j))mask[j>>6]|=U(1)<<(j&63);
 for(;k<N;k++){const U*m=M+14*k;int j=0;while(j<14&&!(m[j]&~mask[j]))j++;if(j==14)break;}
 if(k==N){if(fail<cap){miss[2*fail]=a;miss[2*fail+1]=b;}fail++;}
 }}return fail;
}
// Direct trace test of AB*C, efficiently discarding C's that already
// intersect one set bit of AB. The transposed matrices have actual endpoint
// labels in common with AB, not independently canonicalised seam states.
extern "C" int triples(int N,int la,int ha,const U*R,const U*Col,const int*ij,
 const U*Ct,int*example){
 int neg=0;for(int a=la;a<ha;a++)for(int b=0;b<N;b++){
 const U*x=R+21*a,*y=Col+432*b;U mask[14]={};for(int j=0;j<868;j++){
 int i=ij[j];const U*r=x+3*(i/144),*c=y+3*(i%144);
 if((r[0]&c[0])|(r[1]&c[1])|(r[2]&c[2]))mask[j>>6]|=U(1)<<(j&63);}
 for(int c=0;c<N;c++){const U*z=Ct+14*c;int k=0;while(k<14&&!(mask[k]&z[k]))k++;
 if(k==14){if(!neg){example[0]=a;example[1]=b;example[2]=c;}neg++;}}
 }return neg;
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
                       ('minimal',[ci,up,ip,bp],None),('check',[ci]*5+[up,up,ip,up,ip,ip,ip,ci],ci),
                       ('triples',[ci,ci,ci,up,up,ip,up,ip],ci)]:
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
N0=len(M)
assert hashlib.sha256(blocks(M).tobytes()).hexdigest()=="d2494d8a3dc16ec103aa93dadac5d623c171dc37448997c5e01f617bac74487a"
types=sorted(set(map(canon,S)));rep=[idx[s] for s in types]
rr=np.array([types.index(w[:4]) for w in W]);cc=np.array([idx[w[4:]] for w in W])
ij=(rr*144+cc).astype(np.int32)
def prod(a,b):
    v=dec(a)[O[rep]]@dec(b)[O]
    return enc(v[rr,cc]!=0)
def packrows(a):
    b=np.zeros(a.shape[:-1]+(24,),np.uint8);b[...,:18]=np.packbits(a,axis=-1,bitorder="little")
    return b.view(np.uint64)
def pack(mats):
    N=len(mats)
    R=np.empty((N,7,3),np.uint64);Col=np.empty((N,144,3),np.uint64)
    for k in range(0,N,64):
        x=np.stack([dec(y) for y in mats[k:k+64]])
        R[k:k+len(x)]=packrows(x[:,O[rep]]);Col[k:k+len(x)]=packrows(x[:,O.T])
    return R,Col
small=[];of=[0]
for m in M[:3]:
    small.extend(np.flatnonzero(dec(m)));of.append(len(small))
small=np.array(small,np.int32);of=np.array(of,np.int32)
history={};old=0
while True:
    N=len(M);R,Col=pack(M);MB=blocks(M)
    misses=[]
    for la,ha,lb,hb in ((old,N,0,N),(0,old,old,N)):
        if la==ha or lb==hb:continue
        out=np.zeros((10000,2),np.int32)
        nz=lib.check(N,la,ha,lb,hb,R,Col,ij,MB,small,of,out,len(out))
        assert nz<=len(out)
        misses.extend((int(a),int(b)) for a,b in out[:nz])
    print("library/tested products/misses:",N,N*N-old*old,len(misses),"first:",misses[:8],flush=True)
    if not misses:break
    already=set(M);add={}
    for a,b in misses:
        x=prod(M[a],M[b])
        assert x and not any(m&x==m for m in M)
        for f,y in enumerate(oriented(x)):
            if y not in already: add.setdefault(y,(a,b,f))
    assert add
    print("new orientations and sizes:",len(add),dict(Counter(y.bit_count() for y in add)),flush=True)
    old=N
    for y in sorted(add):
        history[len(M)]=add[y];M.append(y)
    if len(M)-N0>300 or time.monotonic()-start>215:break
else:
    raise AssertionError
if not misses:
    # Old triples are covered by the preceding labelled all-length test,
    # whose seed digest is checked above. Rotate any other triple to put
    # a new matrix first and check it directly.
    trans=np.array([oi[canon(w[4:]+w[:4])] for w in W])
    Ct=blocks(enc(dec(m)[trans]) for m in M)
    ex=np.empty(3,np.int32);neg=0
    for j in range(N0,len(M)):
        t=lib.triples(len(M),j,j+1,R,Col,ij,Ct,ex)
        if t and not neg:print("zero with augmented library:",ex.tolist(),flush=True)
        neg+=t
    print("extra-first labelled trace tests/zeros:",(len(M)-N0)*len(M)**2,neg,
          "all ordered triples covered:",len(M)**3,flush=True)
    print("augmented checksum:",hashlib.sha256(blocks(M).tobytes()).hexdigest(),
          "new recipes (left,right,port-permutation index):",list(history.items())[:48],flush=True)
print("sec:",round(time.monotonic()-start,1),flush=True)
tmp.cleanup()
```
