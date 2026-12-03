```python
import ctypes as ct
import itertools as it
import shutil, subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
import numpy as np

work=Path(tempfile.mkdtemp(prefix="vacancy_tree_"))
print("workspace",work,flush=True)
engine=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <numeric>
using namespace std;
using U=uint64_t;
static int F[64][16];
extern "C" void init(){
 array<int,6> p={0,1,2,3,4,5};
 do{
  int a[6]={};
  for(int j=1;j<6;j++){a[p[j-1]]|=1<<p[j];a[p[j]]|=1<<p[j-1];}
  if(!(a[4]&32))continue;
  int h=0,k=0;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)h|=((a[i]>>j)&1)<<k++;
  F[h][a[4]&15]|=1<<(a[5]&15);
 }while(next_permutation(p.begin(),p.end()));
}
extern "C" void solve(int b,const int* a,int l,const int* t,unsigned char* cap){
 int n=b+l,w=(n+63)/64,s=b*(b+1)*(b+2)/6;
 vector<U>B(n*w);
 auto put=[&](int i,int j){B[i*w+j/64]|=U(1)<<(j%64);};
 for(int i=0;i<b;i++){B[i*w]=a[i]|1<<i;}
 for(int j=0;j<l;j++){
  int v=b+j;fill_n(&B[v*w],w,~U(0));
  B[v*w]=(B[v*w]&~U((1<<b)-1))|t[j];
  for(int i=0;i<b;i++)if(t[j]>>i&1)put(i,v);
 }
 vector<int> v(l);
 vector<U> cls(16*w),ban(16*w);
 for(int i=0;i<b;i++)for(int j=i+1;j<b;j++)for(int k=j+1;k<b;k++)
 for(int m=k+1;m<b;m++){
  int h=((a[i]>>j)&1)|(((a[i]>>k)&1)<<1)|(((a[i]>>m)&1)<<2)
       |(((a[j]>>k)&1)<<3)|(((a[j]>>m)&1)<<4)|(((a[k]>>m)&1)<<5);
  int any=0;for(int z:F[h])any|=z;if(!any)continue;
  fill(cls.begin(),cls.end(),0);fill(ban.begin(),ban.end(),0);
  for(int x=0;x<l;x++){
   v[x]=((t[x]>>i)&1)|(((t[x]>>j)&1)<<1)|(((t[x]>>k)&1)<<2)|(((t[x]>>m)&1)<<3);
   cls[v[x]*w+(b+x)/64]|=U(1)<<((b+x)%64);
  }
  for(int z=0;z<16;z++)for(int u=F[h][z];u;u&=u-1){
   int v0=__builtin_ctz(u);
   for(int f=0;f<w;f++)ban[z*w+f]|=cls[v0*w+f];
  }
  for(int x=0;x<l;x++)for(int f=0;f<w;f++)B[(b+x)*w+f]&=~ban[v[x]*w+f];
 }
 for(int j=b;j<n;j++)put(j,j);
 vector<array<int,3>>cs;vector<int>ix(b*b*b);
 for(int i=0;i<b;i++)for(int j=i;j<b;j++)for(int k=j;k<b;k++){
  ix[(i*b+j)*b+k]=cs.size();cs.push_back({i,j,k});
 }
 vector<vector<int>> next(s);
 vector<U>L(s*w),P(s*w),V(s*w);
 for(int h=0;h<s;h++){
  auto [i,j,k]=cs[h];vector<bool>seen(s);
  for(int x=0;x<n;x++)if(cap[h*n+x])
    L[h*w+x/64]|=U(1)<<(x%64);
  for(int f=0;f<w;f++)L[h*w+f]&=~(B[i*w+f]|B[j*w+f]|B[k*w+f]);
  for(int e=a[i]|(1<<i);e;e&=e-1)for(int f=a[j]|(1<<j);f;f&=f-1)
   for(int g=a[k]|(1<<k);g;g&=g-1){
    int u=__builtin_ctz(e),v=__builtin_ctz(f),z=__builtin_ctz(g);
    if(u>v)swap(u,v);if(v>z)swap(v,z);if(u>v)swap(u,v);
    int h2=ix[(u*b+v)*b+z];if(!seen[h2]){seen[h2]=true;next[h].push_back(h2);}
   }
 }
 while(true){
  fill(P.begin(),P.end(),0);
  for(int h=0;h<s;h++)for(int f=0;f<w;f++)for(U m=L[h*w+f];m;m&=m-1){
   int x=64*f+__builtin_ctzll(m);
   for(int g=0;g<w;g++)P[h*w+g]|=B[x*w+g];
  }
  V=L;
  for(int h=0;h<s;h++)for(int f=0;f<w;f++){
   U v=V[h*w+f];if(v)for(int j:next[h])if(!(v&=P[j*w+f]))break;
   V[h*w+f]=v;
  }
  if(V==L)break;V.swap(L);
 }
 for(int h=0;h<s;h++)for(int x=0;x<n;x++)
  cap[h*n+x]=(L[h*w+x/64]>>(x%64))&1;
}
'''
(work/"t.cpp").write_text(engine)
subprocess.run([shutil.which("c++") or "g++","-O3","-shared","-fPIC","-std=c++17",
                str(work/"t.cpp"),"-o",str(work/"t.so")],check=True)
lib=ct.CDLL(str(work/"t.so"));lib.init()
ptr=lambda a:a.ctypes.data_as(ct.c_void_p)
lib.solve.argtypes=[ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_void_p]
driver=r'''
E=list(it.combinations(range(4),2)); O=[tuple(i for i in range(4) if i!=d) for d in range(4)]
cores={'claw':[(0,1),(0,2),(0,3)],'C4':[(0,1),(1,2),(2,3),(3,0)],
       'diamond':E[:-1],'K4':E}
reps={'claw':[7,31,63],'C4':[19,31,63],'diamond':[1,7,31,43,45,63],'K4':[0,7,30,31,63]}
def graph(n,e):
    a=[0]*n
    for i,j in e:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def enc(a,q):
    return sum(((a[x]>>y)&1)<<j for j,(x,y) in enumerate(it.combinations(q,2)))
def hg(h):
    return graph(4,[e for j,e in enumerate(E) if h>>j&1])
F=np.zeros((1024,32),bool)
for p in it.permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[enc(a,range(5)),a[5]&31]=1
Fany=F.any(axis=1)
@lru_cache(None)
def tuples(b):
    cs=list(it.combinations_with_replacement(range(b),3))
    return cs,{c:i for i,c in enumerate(cs)}
@lru_cache(maxsize=8000)
def projection(b,q):
    x=np.arange(1<<b,dtype=np.uint16)
    return sum(((x>>v)&1)<<i for i,v in enumerate(q))
def extra(a,old=None):
    b=len(a)
    if old is None:
        good=(np.arange(1<<b)&15)!=0
    else:
        good=np.zeros(1<<b,bool);good[old]=True;good[old+(1<<(b-1))]=True
    qs=(it.combinations(range(b),5) if old is None else
        (p+(b-1,) for p in it.combinations(range(b-1),4)))
    for q in qs:
        h=enc(a,q)
        if Fany[h]:good&=~F[h,projection(b,q)]
    return np.flatnonzero(good).astype(np.int32)
def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
def hset(name):
    a=graph(4,cores[name])
    return {enc(hg(h),p) for h in reps[name] for p in it.permutations(range(4))
            if enc(a,p)==enc(a,range(4))}
def state(a,req,H,parent=None):
    b=len(a);cs,ix=tuples(b)
    T=extra(a,None if parent is None else parent[1])
    ids=np.arange(b+len(T));V=np.ones((len(cs),len(ids)),np.uint8)
    if parent is not None:
        oa,ot,ov=parent
        m=len(oa);assert m==b-1
        vs=np.r_[np.arange(m),m+np.searchsorted(ot,a[-1]),
                 m+np.searchsorted(ot,T&((1<<m)-1))]
        ids0=[ix[c] for c in tuples(m)[0]]
        V[ids0,:]=ov[:,vs]
    marks=[[v for c,v in req if c==o] for o in O]
    for q in it.product(*marks):
        h=enc(a,q)
        if h not in H:return None
        for d,o in enumerate(O):
            aux=h
            for j,(u,v) in enumerate(E):
                if d in (u,v):aux&=~(1<<j)
            ts=np.full(len(T),aux,np.int32)
            pi=np.full(b,aux,np.int32)
            for j,(u,v) in enumerate(E):
                if d not in (u,v):continue
                k=q[u+v-d]
                ts|=((T>>k)&1)<<j
                pi|=np.array([((m>>k)&1)<<j for m in a])
            V[ix[o],b:]&=np.isin(ts,list(H))
            V[ix[o],:b]&=np.isin(pi,list(H))
    aa=np.array(a,np.int32)
    lib.solve(b,ptr(aa),len(T),ptr(T),ptr(V))
    if not all(V[ix[c],v] for c,v in req):return None
    return a,T,V
def obstruction(st,req):
    a,T,V=st;b=len(a);cs,ix=tuples(b)
    A=np.array(a);best=None;score=(10**9,10**9)
    # Choose a reply obligation (or an opening) with no already-pinned
    # surviving reply. Each possible new trace then has to be pinned in
    # a real graph, with the indicated cop placement actually survivable.
    def check(cc,ps,xs):
        nonlocal best,score
        no=np.flatnonzero(~V[cc,:b][:,ps].any(axis=1))
        if not len(no):return
        cc=cc[no]
        W=V[cc,b:][:,xs];nn=W.sum(axis=1);j=int(nn.argmin())
        k=(int(nn[j]),0 if cs[cc[j]] in O else 1)
        if k<score:
            score=k;best=cs[cc[j]],T[xs[W[j].astype(bool)]]
    allc=np.arange(len(cs));pp=np.arange(b);xx=np.arange(len(T))
    check(allc,pp,xx)
    for c,r in req:
        steps=[np.flatnonzero(((a[u]|1<<u)>>pp)&1) for u in c]
        cc=np.array(sorted({ix[tuple(sorted(e))] for e in it.product(*steps)}))
        check(cc,pp[((a[r]|1<<r)>>pp)&1!=0],xx[(T>>r)&1!=0])
    return best
def search(name,h,limit,seconds):
    H=hset(name);a=graph(8,cores[name]+[(i,i+4) for i in range(4)]
                         +[(i+4,j+4) for k,(i,j) in enumerate(E) if h>>k&1])
    req=tuple(zip(O,range(4,8)))
    t0=time.monotonic();cnt=[0]*(limit+1);dead=[0]*(limit+1);front=[0]*(limit+1)
    first=[]
    def visit(a,req,parent,dep):
        if time.monotonic()-t0>=seconds:return -1
        cnt[dep]+=1
        st=state(a,req,H,parent)
        if st is None:dead[dep]+=1;return 0
        ob=obstruction(st,req)
        if not dep:first.append(None if ob is None else (ob[0],len(ob[1])))
        if ob is None or dep==limit:front[dep]+=1;return 1
        c,ts=ob
        for t in ts:
            verdict=visit(extend(a,int(t)),req+((c,len(a)),),st,dep+1)
            if verdict:return verdict
        dead[dep]+=1;return 0
    val=visit(a,req,None,0)
    print(name,h,["excluded","unresolved"][val] if val>=0 else "budget",
          "first",first,"visited",cnt,"excluded",dead,"first unresolved",front,flush=True)
'''
(work/"driver.py").write_text(driver)
exec(driver)
for name in cores:
    for h in reps[name]:
        search(name,h,3,10)
```
