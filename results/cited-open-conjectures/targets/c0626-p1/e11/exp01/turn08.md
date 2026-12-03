```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
import ctypes as C
import os, shutil, subprocess, tempfile
import numpy as np

start=monotonic()
native=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <utility>
using namespace std;
static uint16_t add[2187][2187],neg[2187];
static int dig[2187][7],inv[2187],eq[2187],twos[2187],zeros[2187];
extern "C" void init(){
 for(int a=0;a<2187;a++){
  int x=a;
  for(int j=6;j>=0;j--){dig[a][j]=x%3;x/=3;}
  for(int j=0;j<7;j++)neg[a]=3*neg[a]+(3-dig[a][j])%3;
  for(int j=0;j<6;j++){
   if(dig[a][j]==0)zeros[a]|=1<<j;
   if(dig[a][j]==2)twos[a]|=1<<j;
  }
  int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++){
   if(dig[a][i]>dig[a][j])inv[a]|=1<<k;
   if(dig[a][i]==dig[a][j])eq[a]|=1<<k;
  }
  for(int b=0;b<2187;b++)add[a][b]=3*add[a/3][b/3]+(a%3+b%3)%3;
 }
}
struct Search{
 int m,k,pw[18],fr[6],pv[18],fi[2187],sel[18];
 const int *ty,*rev;const unsigned char*g;int*ans;
 long long work=0,budget;
 vector<int> cand[18];
 using Word=pair<int,int>;
 int dfs(int d,int perm,int flip,const vector<Word>&span){
  int p=pw[pv[d]],last=-1;
  if(d && ty[pv[d]]==ty[pv[d-1]])last=sel[d-1];
  for(auto it=upper_bound(cand[d].begin(),cand[d].end(),last);it!=cand[d].end();it++){
   int x=*it;
   if((inv[x]&perm)||(twos[x]&flip))continue;
   if(++work>budget)return -1;
   bool ok=true;
   for(auto a:span){
    ++work;
    if(!g[a.first+p+fi[add[a.second][x]]]){ok=false;break;}
   }
   if(!ok)continue;
   sel[d]=x;
   if(d+1==k){
    for(int i=0;i<6;i++)ans[i]=fr[i];
    for(int i=0;i<k;i++){ans[6+2*i]=pv[i];ans[7+2*i]=sel[i];}
    return 1;
   }
   vector<Word>b;b.reserve(3*span.size());
   for(auto a:span){
    b.emplace_back(a.first+p,add[a.second][x]);
    b.emplace_back(a.first+2*p,add[a.second][neg[x]]);
   }
   b.insert(b.end(),span.begin(),span.end());
   int r=dfs(d+1,perm&eq[x],flip&zeros[x],b);
   if(r)return r;
  }
  return 0;
 }
 int run(){
  k=m-6;int p=3;
  for(int i=m-1;i>=0;i--){pw[i]=p;p*=3;}
  for(int mask=0;mask<(1<<m);mask++){
   if(__builtin_popcount((unsigned)mask)!=6)continue;
   bool ok=true;
   for(int i=1;i<m;i++)if(ty[i]==ty[i-1] && (mask>>i&1) && !(mask>>(i-1)&1)){ok=false;break;}
   if(!ok)continue;
   int n=0,v=0;
   for(int i=0;i<m;i++){if(mask>>i&1)fr[n++]=i;else pv[v++]=i;}
   int perm=0,flip=0,bit=0;
   for(int i=0;i<6;i++){
    if(rev[fr[i]])flip|=1<<i;
    for(int j=i+1;j<6;j++,bit++)if(ty[fr[i]]==ty[fr[j]])perm|=1<<bit;
   }
   for(int x=0;x<2187;x++){
    int u=dig[x][6];
    for(int j=0;j<6;j++)u+=pw[fr[j]]*dig[x][j];
    fi[x]=u;
   }
   for(int i=0;i<k;i++){
    auto &v=cand[i];v.clear();
    for(int x=0;x<2187;x++){
     if(rev[pv[i]] && x>neg[x])continue;
     if(!g[pw[pv[i]]+fi[x]])continue;
     bool fit=true;
     for(int j=5;j>=0 && fr[j]>pv[i];j--)if(dig[x][j]){fit=false;break;}
     if(fit)v.push_back(x);
    }
    if(v.empty()){ok=false;break;}
   }
   if(ok){int r=dfs(0,perm,flip,{{0,0}});if(r)return r;}
  }
  return 0;
 }
};
extern "C" int solve(int m,const unsigned char*g,const int*t,const int*v,int*a,long long b,long long*w){
 Search s;s.m=m;s.g=g;s.ty=t;s.rev=v;s.ans=a;s.budget=b;
 int r=s.run();*w=s.work;return r;
}
'''
tmp=tempfile.TemporaryDirectory()
lib=os.path.join(tmp.name,"k.so")
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",lib],
               input=native,text=True,check=True)
so=C.CDLL(lib); so.init()
so.solve.argtypes=[C.c_int]+[C.c_void_p]*4+[C.c_longlong,C.POINTER(C.c_longlong)]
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

@lru_cache(45)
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
    if m==0: return np.array([0],np.uint8),np.array([0],np.int32)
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

def solve(g,ins,budget,signed=True):
    ids={x:i for i,x in enumerate(sorted(set(ins)))}
    ts=np.array([ids[x] for x in ins],np.int32)
    # D(a,a) is independently reversible. A lexicographically minimal
    # row matrix under all allowed permutations and sign changes has
    # positive first nonzeros in reversible columns and smaller signed rows.
    rev=np.array([signed and x[0]=="D" and x[1]==x[2] for x in ins],np.int32)
    a=np.full(40,-1,np.int32); work=C.c_longlong()
    g=np.ascontiguousarray(g,dtype=np.uint8)
    r=so.solve(len(ins),g.ctypes.data,ts.ctypes.data,rev.ctypes.data,a.ctypes.data,
               budget,C.byref(work))
    return r,a,work.value

def order(xs):
    a=sorted(xs,key=lambda x:(x[1]+x[2],min(x[1:]),x),reverse=True)
    nz=[i for i,x in enumerate(a) if ct(x)[0]]
    if nz: a.append(a.pop(nz[-1]))
    return tuple(a),bool(nz)

def certify(v,xs,m,a):
    R=len(xs); p=np.zeros((R,6),int); h=np.zeros(R,int)
    p[a[:6]]=np.eye(6,dtype=int)
    for j in range(m-6):
        i,x=a[6+2*j:8+2*j]
        d=[(int(x)//3**k)%3 for k in range(6,-1,-1)]
        p[i]=(-np.array(d[:6]))%3; h[i]=d[6]
    c=np.array([ct(x)[0] for x in xs])
    off=sum(ct(x)[1] for x in (v,)+xs)%3
    if R>m:
        assert R==m+1 and c[-1]
        p[-1]=(-c[-1]*(c@p))%3
        h[-1]=(-c[-1]*(c@h+off))%3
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

if __name__=="__main__":
    # Regression on the complete previous stratum, then the next two.
    for R in (12,13,14):
        rows=[]; num=Counter()
        for spec,S in enumerate(spectra):
            for v,xs in shapes(S,R):
                num[spec]+=1
                if root(v,xs,spec!=0):
                    a,c=order(xs); rows.append((spec,v,a,R-int(c)))
        print("R",R,"spectra",list(num.values()),"post-root",len(rows),flush=True)
        for m in range(7,min(R,11)+1):
            if not rows: break
            nxt=[]; ctres=Counter(); work=0
            for k,(sp,v,a,last) in enumerate(rows):
                if monotonic()-start>252:
                    ctres["not run"]=len(rows)-k
                    nxt.extend(rows[k:])
                    break
                g=allowed(a[:m],(v,)+a[m:],sp!=0)
                r,sol,w=solve(g,a[:m],35000000); work+=w
                if R==12 and m==8 and k%29==0:
                    rr,_,_=solve(g,a[:m],35000000,False)
                    assert rr==r
                ctres[{0:"excluded",1:"admits",-1:"budget"}[r]]+=1
                if r:
                    nxt.append((sp,v,a,last))
                    if r==1 and m==last: certify(v,a,m,sol)
            print(" m",m,dict(ctres),"work",work,"seconds",round(monotonic()-start,1),flush=True)
            rows=nxt
            if monotonic()-start>252: break
        if R==12: assert not rows
        print("remaining",R,dict(Counter(sp for sp,v,a,last in rows)),
              "first",rows[:1],flush=True)
        if monotonic()-start>252: break
    tmp.cleanup()
```
