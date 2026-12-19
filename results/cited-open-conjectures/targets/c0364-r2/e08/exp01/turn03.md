```python
from itertools import product, permutations
from collections import defaultdict, Counter
from pathlib import Path
import ctypes, shutil, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
def geom(n):
    adj = defaultdict(list)
    def tri(a,b,c):
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            adj[tuple(sorted((x,y)))].append(z)
    for i in range(n):
        for j in range(n-i):
            tri((i,j),(i+1,j),(i,j+1))
            if i+j+2<=n:
                tri((i+1,j),(i,j+1),(i+1,j+1))
    return [(e,tuple(o)) for e,o in sorted(adj.items()) if len(o)==2]

G=geom(4)
edges=[e for e,o in G]
ix={e:i for i,e in enumerate(edges)}
V=[(1,1),(1,2),(2,1)]
A=np.array([[int(v in e)-int(v in o) for v in V] for e,o in G])
moves=sorted((p for p in product(range(-3,4),repeat=3) if any(p)),
             key=lambda p:(sum(map(abs,p)),p))
D=np.maximum(0,-np.array(moves)@A.T)
stride=int(D.max())+1
def enc(x,k):
    return sum(((1<<int(t))-1)<<(k*i) for i,t in enumerate(x))
def dec(x,k):
    return tuple(((x>>(k*i))&((1<<k)-1)).bit_count() for i in range(18))
def minimal(rows):
    a=[]
    for x in sorted(set(rows),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in a): a.append(x)
    return a
req=[[0],[],[],[]]
for row in D:
    x=enc(row,stride)
    for j in (3,2,1):
        req[j]=minimal(req[j]+[x|y for y in req[j-1]])
four=sorted((dec(x,stride) for x in req[3]),key=lambda d:(sum(t>0 for t in d),sum(d),d))
assert list(map(len,req))==[1,14,75,220]
INF=10**6
eq=[defaultdict(int) for _ in edges]
gt=[defaultdict(int) for _ in edges]
for j,row in enumerate(four):
    for i,t in enumerate(row):
        eq[i][t]|=1<<j
        for c in range(t): gt[i][c]|=1<<j
def maximal(u,processed):
    once=twice=0
    finite=[(i,c) for i,c in enumerate(u) if c<INF]
    for i,c in finite:
        b=gt[i][c]; twice|=b&once; once|=b
    unique=processed&once&~twice
    return all(unique&eq[i][c+1] for i,c in finite)
boxes={(INF,)*18}
for j,d in enumerate(four):
    supp=[(i,t) for i,t in enumerate(d) if t]
    new=set()
    for u in boxes:
        if any(u[i]<t for i,t in supp): new.add(u); continue
        for i,t in supp:
            w=u[:i]+(t-1,)+u[i+1:]
            if w not in new and maximal(w,(1<<(j+1))-1): new.add(w)
    boxes=new
def perm(v,p):
    q=(*v,4-sum(v))
    return (q[p[0]],q[p[1]])
actions=[[ix[tuple(sorted(perm(v,p) for v in e))] for e in edges]
         for p in permutations(range(3))]
def canon(u):
    return min(tuple(u[i] for i in a) for a in actions)
reps=sorted({canon(u) for u in boxes})
assert (len(boxes),len(reps))==(5529,925)
# Every actual slack vector satisfies these exact opposite-radii identities.
ident=[]
for v in V:
    ds=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    h=[ix[tuple(sorted((v,(v[0]+x,v[1]+y))))] for x,y in ds]
    for i,j in permutations((0,2,4),2):
        ident.append((h[i],h[(j+3)%6],h[(i+3)%6],h[j]))
def tighten(u):
    a=list(u)
    while True:
        old=a[:]
        for x,y,z,w in ident:
            a[x]=min(a[x],a[z]+a[w])
            a[y]=min(a[y],a[z]+a[w])
        if old==a: return canon(a)
tight=sorted({tighten(u) for u in reps})
print("boxes / orbits / distinct tightened orbits:",len(boxes),len(reps),len(tight),flush=True)

source=r'''
#include <vector>
#include <algorithm>
using namespace std;
const int I=100000000;
struct S {
 int n,m,limit,found=0,nodes=0,status=0;
 const int*r;int*out;
 bool close(vector<int>&d){
  for(;;){
   bool change=false;
   for(int t=0;t<m;t++){
    const int*s=r+5*t;
    for(int i=0;i<2;i++)for(int j=2;j<4;j++){
     int a=s[i],b=s[j],k=d[s[5-j]*n+s[1-i]];
     if(k==I)continue;
     int z=k+s[4];
     if(z<d[a*n+b]){
      if(d[b*n+a]!=I && z+d[b*n+a]<0)return false;
      d[a*n+b]=z;change=true;
     }
    }
   }
   for(int k=0;k<n;k++)for(int i=0;i<n;i++){
    int x=d[i*n+k];if(x==I)continue;
    int *p=&d[i*n], *q=&d[k*n];
    for(int j=0;j<n;j++)if(q[j]!=I && x+q[j]<p[j]){
     if(i==j)return false;
     p[j]=x+q[j];change=true;
    }
   }
   if(!change)return true;
  }
 }
 void dfs(vector<int>d){
  if(status||found>=limit)return;
  if(++nodes>10000){status=-2;return;}
  if(!close(d))return;
  int a=-1,b=-1,w=I;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   if(d[i*n+j]==I||d[j*n+i]==I)continue;
   int t=d[i*n+j]+d[j*n+i];
   if(t>0 && t<w){w=t;a=i;b=j;}
  }
  if(a<0){
   for(int i=1;i<n;i++)if(d[i*n]==I||d[i]==I){status=-1;return;}
   for(int j=0;j<m;j++){
    const int*s=r+5*j;
    if(d[s[0]*n]+d[s[1]*n]-d[s[2]*n]-d[s[3]*n]>s[4])return;
   }
   for(int i=0;i<n;i++)out[found*n+i]=d[i*n];
   found++;return;
  }
  int lo=-d[b*n+a],hi=d[a*n+b];
  for(int t=lo;t<=hi&&!status&&found<limit;t++){
   d[a*n+b]=t;d[b*n+a]=-t;dfs(d);
  }
 }
};
extern "C" int solve(int n,int m,const int*r,int limit,int*out,int*nodes){
 S s;s.n=n;s.m=m;s.r=r;s.limit=limit;s.out=out;
 vector<int>d(n*n,I);for(int i=0;i<n;i++)d[i*n+i]=0;
 s.dfs(d);*nodes=s.nodes;return s.status?s.status:s.found;
}
'''
tmp=tempfile.TemporaryDirectory()
p=Path(tmp.name)
(p/"solve.cpp").write_text(source)
subprocess.run([shutil.which("c++") or "g++","-std=c++11","-shared","-fPIC","-O3",
                str(p/"solve.cpp"),"-o",str(p/"solve.so")],check=True)
lib=ctypes.CDLL(str(p/"solve.so"))
ci=ctypes.c_int
ptr=ctypes.POINTER(ci)
lib.solve.argtypes=[ci,ci,ptr,ci,ptr,ptr]
lib.solve.restype=ci

class Lift:
    def __init__(self,k):
        n=4*k
        slots={}
        for i,e in enumerate(edges):
            line=[tuple((k-t)*x+t*y for x,y in zip(*e)) for t in range(k+1)]
            for a,b in zip(line,line[1:]): slots[tuple(sorted((a,b)))]=i
        vs=[(i,j) for i in range(1,n) for j in range(1,n-i)]
        self.n=len(vs)+1
        vi={v:i+1 for i,v in enumerate(vs)}
        g=geom(n)
        self.r=np.array([[vi.get(v,0) for v in o+e] for e,o in g],dtype=np.int32)
        self.slot=np.array([slots.get(e,18) for e,o in g])
        assert all((self.slot==j).sum()==k for j in range(18))
    def run(self,u,limit=32):
        caps=np.array((*u,0))[self.slot]
        rows=np.ascontiguousarray(np.column_stack((self.r,caps))[caps!=INF],dtype=np.int32)
        out=np.zeros((limit,self.n),dtype=np.int32)
        nodes=ci()
        c=lib.solve(self.n,len(rows),rows.ctypes.data_as(ptr),limit,
                    out.ctypes.data_as(ptr),ctypes.byref(nodes))
        if not 0<c<limit: return c,None
        X=out[:c]
        assert len(set(map(tuple,X)))==c
        a,b,d,e=self.r.T
        z=X[:,a]+X[:,b]-X[:,d]-X[:,e]
        if np.any(self.slot==18): assert np.all(z[:,self.slot==18]<=0)
        needs=np.maximum(0,np.column_stack([z[:,self.slot==s].max(axis=1) for s in range(18)]))
        assert np.all(needs<=u) and np.any(np.all(X==0,axis=1))
        return c,needs

lifts=[Lift(k) for k in (1,2,3)]
todo=[]
h=Counter()
for i,u in enumerate(tight):
    c1,d1=lifts[0].run(u)
    if 0<=c1<3: h[c1,None]+=1;continue
    c2,d2=lifts[1].run(u)
    h[c1,c2]+=1
    todo.append((i,c1,c2,d1,d2))
print("joint base/double upper counts (None: base excludes three):",dict(h),flush=True)
todo.sort(key=lambda t:(t[2]!=5,t[0]))
hist=Counter()
bad=Counter()
unresolved=[]
firstbad=None
exact_signatures=Counter()
# Thirty disjoint batches, putting forced-five upper counts first.
for batch in range(30):
    for i,c1,c2,d1,d2 in todo[len(todo)*batch//30:len(todo)*(batch+1)//30]:
        c3,d3=lifts[2].run(tight[i])
        hist[c1,c2,c3]+=1
        if any(d is None for d in (d1,d2,d3)):
            unresolved.append(i);continue
        stride=max(1,int(max(d.max() for d in (d1,d2,d3))))
        ns=[[enc(v,stride) for v in d] for d in (d1,d2,d3)]
        joins={0}
        for v in set().union(*ns):
            joins.update([s|v for s in joins])
        sig=set()
        for s in joins:
            counts=tuple(sum((v&s)==v for v in row) for row in ns)
            if counts[0]!=3: continue
            sig.add(counts)
            if counts not in ((3,5,7),(3,6,10)):
                bad[counts]+=1
                if firstbad is None:
                    firstbad=(i,tight[i],dec(s,stride),counts)
        exact_signatures.update(sig)
    if batch in (0,9,19,29):
        print("batch",batch+1,"upper-count histogram",dict(hist),
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("exact simultaneous count signatures (number of relaxed boxes):",dict(exact_signatures))
print("anomalous demand joins:",dict(bad),"first:",firstbad)
print("unresolved boxes:",len(unresolved),unresolved[:40])
tmp.cleanup()
```
