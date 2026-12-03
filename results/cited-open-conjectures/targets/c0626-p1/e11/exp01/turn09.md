```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
import ctypes as C
import os, shutil, subprocess, tempfile
import numpy as np

# Change the basis of the RELATION space, not just the ordering of points.
# With six free projected columns, the tagged kernel is a graph
# X:F3^(m-6) -> F3^7. For EVERY u, the occupancy test gives a domain
# D(u) for X(u). A single empty domain rejects this choice of free columns.
# Build a basis from the most restrictive cosets, then test all their
# elements. Equal-type dependent coordinates share identical domain tables.
start=monotonic()
native=r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <utility>
#include <vector>
using namespace std;
static uint16_t ad[2187][2187],ng[2187];
static int dig[2187][7],inv[2187],eqv[2187],two[2187],zero[2187],used[2187];
extern "C" void init(){
 for(int a=0;a<2187;a++){
  int x=a;
  for(int i=6;i>=0;i--){dig[a][i]=x%3;x/=3;}
  for(int i=0;i<7;i++)ng[a]=3*ng[a]+(3-dig[a][i])%3;
  for(int i=0,b=0;i<6;i++){
   (dig[a][i]?used[a]:zero[a])|=1<<i;
   if(dig[a][i]==2)two[a]|=1<<i;
   for(int j=i+1;j<6;j++,b++){
    if(dig[a][i]>dig[a][j])inv[a]|=1<<b;
    if(dig[a][i]==dig[a][j])eqv[a]|=1<<b;
   }
  }
  for(int b=0;b<2187;b++)ad[a][b]=3*ad[a/3][b/3]+(a%3+b%3)%3;
 }
}
struct Dom{
 array<unsigned char,2187> g;
 vector<int> xs;
};
struct Search{
 int m,k,N,fr[6],pv[7],pw[14],fp[2187],rid[2187],last[2187],rep[7];
 int perm,flip,units[7],pick[7];
 const int *ty,*rv;const unsigned char*g;int*ans;
 long long budget,work=0,empty=0,bases=0;
 vector<Dom> dom;
 vector<int> span[8],check[7];
 int dfs(int d,int perm,int flip,const vector<int>&im){
  int u=rep[d];
  for(int x:dom[rid[u]].xs){
   if((inv[x]&perm)||(two[x]&flip))continue;
   if(++work>budget)return -1;
   bool ok=true;
   for(int j:check[d]){
    ++work;int y=ad[x][im[j]],a=ad[u][span[d][j]];
    if(!dom[rid[a]].g[y]){ok=false;break;}
   }
   if(!ok)continue;
   vector<int> nxt=im;nxt.reserve(im.size()*3);
   for(auto z:im)nxt.push_back(ad[z][x]);
   for(auto z:im)nxt.push_back(ad[z][ng[x]]);
   if(d+1==k){
    for(int i=0;i<6;i++)ans[i]=fr[i];
    for(int i=0;i<k;i++){
     auto &s=span[k];int j=find(s.begin(),s.end(),units[i])-s.begin();
     ans[6+2*i]=pv[i];ans[7+2*i]=nxt[j];
    }
    return 1;
   }
   int r=dfs(d+1,perm&eqv[x],flip&zero[x],nxt);
   if(r)return r;
  }
  return 0;
 }
 int basis(int mask){
  int b=0,p=0;
  for(int i=0;i<m;i++)if(mask>>i&1)fr[b++]=i;else pv[p++]=i;
  perm=flip=0;
  for(int i=0,t=0;i<6;i++){
   if(rv[fr[i]])flip|=1<<i;
   for(int j=i+1;j<6;j++,t++)if(ty[fr[i]]==ty[fr[j]])perm|=1<<t;
  }
  for(int x=0;x<2187;x++){
   fp[x]=dig[x][6];
   for(int j=0;j<6;j++)fp[x]+=pw[fr[j]]*dig[x][j];
  }
  dom.clear();vector<int> seen(N,-1);
  for(int u=0;u<N;u++){
   int off=0,top=-1,key=0;
   for(int i=0;i<k;){
    int j=i,d[3]={};
    for(;j<k && ty[pv[i]]==ty[pv[j]];j++){
     int v=dig[u][7-k+j];d[v]++;off+=pw[pv[j]]*v;
     if(v)top=pv[j];
    }
    for(int v=0;v<3;v++)for(int t=0;t<d[v];t++)key=3*key+v;
    i=j;
   }
   int lim=0;for(int f=0;f<6;f++)if(fr[f]>top)lim|=1<<f;
   // Equal-type coordinates are consecutive in this experiment's prefix.
   // Their free columns are first, so the echelon bound is invariant.
   if(seen[key]<0){
    int id=dom.size();seen[key]=id;dom.emplace_back();
    auto &d=dom.back();
    for(int x=0;x<2187;x++){
     bool ok=!(used[x]&lim) && g[off+fp[x]];
     d.g[x]=ok;if(ok)d.xs.push_back(x);
    }
    if(d.xs.empty()){empty++;return 0;}
   }
   rid[u]=seen[key];
  }
  auto size=[&](int u){return dom[rid[u]].xs.size();};
  span[0]={0};
  for(int d=0;d<k;d++){
   auto &s=span[d];vector<char> mark(N,0);
   for(int a:s)mark[a]=1;
   double best=1e100;int pivot=-1;
   for(int u=1;u<N;u++)if(!mark[u]){
    double score=0;int low=u;
    for(int a:s){
     int v=ad[a][u];mark[v]=mark[ng[v]]=1;
     score+=log((double)size(v));if(size(v)<size(low))low=v;
    }
    if(score<best){best=score;pivot=low;}
   }
   int u=rep[d]=pivot;
   auto &v=check[d];v.clear();
   for(int j=1;j<(int)s.size();j++)v.push_back(j);
   sort(v.begin(),v.end(),[&](int i,int j){return size(ad[s[i]][u])<size(ad[s[j]][u]);});
   span[d+1]=s;
   for(int a:s)span[d+1].push_back(ad[a][u]);
   for(int a:s)span[d+1].push_back(ad[a][ng[u]]);
  }
  return dfs(0,perm,flip,{0});
 }
 int run(){
  k=m-6;N=1;for(int i=k-1;i>=0;i--){units[i]=N;N*=3;}
  int p=3;for(int i=m-1;i>=0;i--){pw[i]=p;p*=3;}
  for(int mask=0;mask<(1<<m);mask++){
   if(__builtin_popcount((unsigned)mask)!=6)continue;
   bool ok=true;
   for(int i=1;i<m;i++)if(ty[i]==ty[i-1] && (mask>>i&1) && !(mask>>(i-1)&1)){ok=false;break;}
   if(ok){bases++;int r=basis(mask);if(r)return r;}
  }
  return 0;
 }
};
extern "C" int solve(int m,const unsigned char*g,const int*t,const int*v,int*a,long long b,long long*w){
 Search s;s.m=m;s.g=g;s.ty=t;s.rv=v;s.ans=a;s.budget=b;
 int r=s.run();w[0]=s.work;w[1]=s.bases;w[2]=s.empty;return r;
}
'''
tmp=tempfile.TemporaryDirectory()
lib=os.path.join(tmp.name,"k.so")
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",lib],
               input=native,text=True,check=True)
so=C.CDLL(lib); so.init()
so.solve.argtypes=[C.c_int]+[C.c_void_p]*4+[C.c_longlong,C.c_void_p]
so.solve.restype=C.c_int

U=np.uint64; FULL=(1<<48)-1
LOW=tuple((1+(1<<16)+(1<<32))*((1<<(16-j))-1) for j in range(16))
spectra=({1:16,2:7},{1:15,2:6,3:1},{1:16,2:5,4:1},{1:15,2:5,5:1})

@lru_cache(None)
def ct(x):
    k,a,b=x
    return ((0 if k=="V" else a-b if k=="D" else a+b)%3,
            (a-b if k in ("V","S") else 0)%3)

@lru_cache(None)
def opts(x,d,cut):
    k,a,b=x
    if cut: a-=3*(a>=3); b-=3*(b>=3)
    return tuple(sorted({(i+j,(i-j if k in ("V","S") else 0)%3)
        for i in range(a+1) for j in range(b+1)
        if ((0 if k=="V" else i-j if k=="D" else i+j)-d)%3==0}))

@lru_cache(140000)
def sector(xs,q,cut):
    if not xs: return 1
    x=xs[-1]; v=sector(xs[:-1],q,cut); w=0
    for j,t in opts(x,q*ct(x)[0]%3,cut):
        u=(v&LOW[j])<<j
        w|=((u<<(16*t))&FULL)|(u>>(48-16*t))
    return w

@lru_cache(22)
def prefix(xs,cut):
    if not xs: return np.ones(1,dtype=U)
    x=xs[-1]; v=prefix(xs[:-1],cut); rows=[]
    for d in range(3):
        w=np.zeros_like(v)
        for j,t in opts(x,d,cut):
            u=(v&U(LOW[j]))<<U(j)
            w|=((u<<U(16*t))&U(FULL))|(u>>U(48-16*t))
        rows.append(w)
    return np.stack(rows,axis=1).reshape(-1)

@lru_cache(90000)
def match(v,n,tag):
    w=0
    for t in range(3):
        p=(v>>(16*((tag-t)%3)))&((1<<(n+1))-1)
        while p:
            b=p&-p; p-=b
            w|=1<<(16*t+n+1-b.bit_length())
    return U(w)

def shapes(S,R):
    weights=sorted(S)
    for a,b in product([i for i in weights if i%2],repeat=2):
        rem=Counter(S); rem[a]-=1; rem[b]-=1
        if min(rem.values())<0: continue
        uv=[(k,i,j) for i in weights for j in weights for k in ("D","S")
            if (k=="S" or i>=j) and rem[i] and rem[j]]
        def walk(idx,ds):
            n=len(ds)+sum(rem.values())
            if n<R: return
            if n==R:
                yield ds+tuple(("I",i,0) for i in weights for _ in range(rem[i]))
                return
            for t in range(idx,len(uv)):
                k,i,j=uv[t]
                if rem[i]>0 and rem[j]>int(i==j):
                    rem[i]-=1; rem[j]-=1
                    yield from walk(t,ds+(uv[t],))
                    rem[i]+=1; rem[j]+=1
        for xs in walk(0,()): yield ("V",a,b),xs

def root(v,xs,cut):
    h=sum(ct(x)[0]!=0 for x in xs)
    off=sum(ct(x)[1] for x in (v,)+xs)%3
    if h in (1,2) or (not h and off): return False
    for q in range(3) if h else (0,):
        t=16*(q*off%3)
        A=sector((v,)+xs,q,False)
        if A&(1<<(t+15)) or (q and A&(1<<(t+3))): return False
        if cut and sector((v,)+xs,q,True)&(1<<(t+6)): return False
    return True

@lru_cache(None)
def geometry(m):
    if not m: return np.array([0],np.uint8),np.array([0],np.int32)
    w,n=geometry(m-1)
    return ((w[:,None]+np.array([0,1,1],np.uint8)).ravel(),
            (3*n[:,None]+np.array([0,2,1],np.int32)).ravel())

def allowed(ins,ext,cut):
    m=len(ins); wt,neg=geometry(m)
    coeff=[ct(x)[0] for x in ins]
    out=sum(ct(x)[0]!=0 for x in ext)
    off=sum(ct(x)[1] for x in ins+ext)%3
    assert out or not any(coeff)
    A=prefix(ins,False)
    if cut: B=prefix(ins,True)
    g=np.ones((len(A),3),bool)
    axes=tuple(i for i,c in enumerate(coeff) if c)
    for q in range(3) if out else (0,):
        raw=np.empty_like(g)
        e=sector(ext,q,False)
        if cut: f=sector(ext,q,True)
        for t in range(3):
            n=(q*off-t)%3
            raw[:,t]=(A&(match(e,15,n)|match(e,3,n)))==0
            if cut: raw[:,t]&=(B&match(f,6,n))==0
        raw[wt+(out if q else 0)<3]=False
        if q and axes:
            raw=np.roll(raw.reshape((3,)*(m+1)),tuple(-q*coeff[i] for i in axes),
                        axis=axes).reshape(-1,3)
        g&=raw
    g &= g[neg][:,[0,2,1]]
    g[0,0]=True
    return g

def solve(g,ins,budget):
    ids={x:i for i,x in enumerate(sorted(set(ins)))}
    ts=np.array([ids[x] for x in ins],np.int32)
    assert len(list(__import__('itertools').groupby(ts)))==len(ids)
    rev=np.array([x[0]=="D" and x[1]==x[2] for x in ins],np.int32)
    a=np.full(32,-1,np.int32); w=np.zeros(3,np.int64)
    g=np.ascontiguousarray(g,dtype=np.uint8)
    r=so.solve(len(ins),g.ctypes.data,ts.ctypes.data,rev.ctypes.data,a.ctypes.data,
               budget,w.ctypes.data)
    return r,a,w

def order(xs):
    a=sorted(xs,key=lambda x:(x[1]+x[2],min(x[1:]),x),reverse=True)
    nz=[i for i,x in enumerate(a) if ct(x)[0]]
    if nz: a.append(a.pop(nz[-1]))
    return tuple(a),bool(nz)

def decode(m,a):
    mid=np.zeros(m,int); proj=np.zeros((m,6),int)
    proj[a[:6]]=np.eye(6,dtype=int)
    for j in range(m-6):
        i,x=a[6+2*j:8+2*j]
        d=[(int(x)//3**k)%3 for k in range(6,-1,-1)]
        proj[i]=(-np.array(d[:6]))%3; mid[i]=d[6]
    return proj,mid

def certify(v,xs,m,a):
    R=len(xs); p,h=decode(m,a)
    c=np.array([ct(x)[0] for x in xs])
    off=sum(ct(x)[1] for x in (v,)+xs)%3
    if R>m:
        assert R==m+1 and c[-1]
        p=np.vstack((p,-c[-1]*(c[:-1]@p)%3))
        h=np.append(h,-c[-1]*(c[:-1]@h+off)%3)
    T=[(0,)*6+(1,)]*v[1]+[(0,)*6+(2,)]*v[2]
    for i,(k,A,B) in enumerate(xs):
        for s,t,w in ((1,int(k=="S"),A),(-1 if k=="D" else 1,-int(k=="S"),B)):
            T+=[tuple(map(int,(s*p[i])%3))+(int((s*h[i]+t)%3),)]*w
    assert len(T)==30 and not (np.sum(T,axis=0)%3).any()
    supp=set(T)
    assert all(tuple((-x-y)%3 for x,y in zip(g,j)) not in supp
               for g in supp for j in supp if g!=j)
    S=T[1:]
    dp=np.zeros((16,)+(3,)*7,dtype=np.int64); dp[(0,)*8]=1
    for g in S: dp[1:]+=np.roll(dp[:-1],g,axis=tuple(range(1,8)))
    N=int(dp[(15,)+(0,)*7])
    print("full lift: S multiplicities",sorted(Counter(S).items()),"indexed N15",N,flush=True)
    assert N==0

# Check both decisions and reconstruction for nonsymmetric planted graphs.
rng=np.random.default_rng(8149)
for m in (8,9,10):
    for dim in (m-7,m-6):
        for trial in range(2):
            B=rng.integers(0,3,(dim,m+1))
            B[:,:dim]=np.eye(dim,dtype=int)
            B[:,:m]=B[:,rng.permutation(m)]
            words=(np.array(list(product(range(3),repeat=dim)))@B)%3
            g=np.zeros((3**m,3),bool)
            g[words[:,:m]@(3**np.arange(m-1,-1,-1)),words[:,-1]]=True
            r,a,_=solve(g,tuple(("I",i,0) for i in range(m)),5000000)
            assert r==int(dim==m-6)
            if r:
                p,h=decode(m,a)
                assert not (words[:,:m]@p%3).any()
                assert np.array_equal(words[:,:m]@h%3,words[:,-1])

for R in (12,13,14,15):
    rows=[]
    for s,S in enumerate(spectra):
        for v,xs in shapes(S,R):
            if root(v,xs,s!=0):
                a,c=order(xs); rows.append((s,v,a,R-int(c)))
    print("R",R,"post-root",len(rows),flush=True)
    for m in (7,8,9,10,11,12,13):
        if not rows or m>R: break
        nxt=[]; ctres=Counter(); work=np.zeros(3,np.int64)
        for i,(s,v,a,last) in enumerate(rows):
            if monotonic()-start>258:
                ctres["not run"]=len(rows)-i; nxt.extend(rows[i:]); break
            if m>last:
                nxt.append((s,v,a,last)); continue
            g=allowed(a[:m],(v,)+a[m:],s!=0)
            r,sol,w=solve(g,a[:m],2000000 if m<11 else 8000000)
            work+=w; ctres[{0:"excluded",1:"admits",-1:"budget"}[r]]+=1
            if r:
                nxt.append((s,v,a,last))
                if r==1 and m==last: certify(v,a,m,sol)
        print(" m",m,dict(ctres),"tests/bases/empty-domain",list(map(int,work)),
              "seconds",round(monotonic()-start,1),flush=True)
        rows=nxt
        if monotonic()-start>258: break
    if R==12: assert not rows
    print("remaining",R,dict(Counter(s for s,v,a,l in rows)),"first",rows[:1],flush=True)
    if monotonic()-start>258: break
tmp.cleanup()
```
