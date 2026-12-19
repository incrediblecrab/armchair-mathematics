```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
import ctypes as C
import os
import shutil
import subprocess
import tempfile
import numpy as np

# Finish the first unresolved direction count, R=12. A pivot is a
# dependent projected direction; its normalized relation has a 1 there,
# six free coefficients, and one midpoint-tag evaluation. Test its
# ENTIRE coset modulo previously selected rows before adjoining it.
# No rolling a 3^m-sized array at every search node.
start=monotonic()
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
static uint16_t plus7[2187][2187], neg7[2187];
static int digs[2187][7], invs[2187], eqs[2187];
extern "C" void init() {
  for(int a=0;a<2187;a++){
    int x=a;
    for(int j=6;j>=0;j--){digs[a][j]=x%3;x/=3;}
    int n=0,k=0;
    for(int j=0;j<7;j++) n=3*n+(3-digs[a][j])%3;
    neg7[a]=n;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++){
      if(digs[a][i]>digs[a][j]) invs[a]|=1<<k;
      if(digs[a][i]==digs[a][j]) eqs[a]|=1<<k;
    }
    for(int b=0;b<2187;b++)
      plus7[a][b]=3*plus7[a/3][b/3]+(a%3+b%3)%3;
  }
}
struct Search{
  int m,k,pw[16],fr[6],pv[16],fi[2187],chosen[16];
  const int *type;
  const unsigned char *g;
  int *answer;
  long long work=0,budget;
  vector<int> cand[16];
  using Word=pair<int,int>;
  int extend(int d,int sym,const vector<Word>& span){
    int p=pw[pv[d]];
    for(int x:cand[d]){
      if(invs[x]&sym) continue;
      if(d && type[pv[d]]==type[pv[d-1]] && x<=chosen[d-1]) continue;
      if(++work>budget) return -1;
      bool ok=true;
      for(auto a:span){
        ++work;
        if(!g[a.first+p+fi[plus7[a.second][x]]]){ok=false;break;}
      }
      if(!ok) continue;
      chosen[d]=x;
      if(d+1==k){
        for(int i=0;i<6;i++)answer[i]=fr[i];
        for(int i=0;i<k;i++){
          answer[6+2*i]=pv[i]; answer[7+2*i]=chosen[i];
        }
        return 1;
      }
      vector<Word> next; next.reserve(3*span.size());
      next.insert(next.end(),span.begin(),span.end());
      for(auto a:span){
        next.emplace_back(a.first+p,plus7[a.second][x]);
        next.emplace_back(a.first+2*p,plus7[a.second][neg7[x]]);
      }
      int r=extend(d+1,sym&eqs[x],next);
      if(r) return r;
    }
    return 0;
  }
  int run(){
    k=m-6;
    int pow=3;for(int i=m-1;i>=0;i--){pw[i]=pow;pow*=3;}
    for(int bm=0;bm<(1<<m);bm++){
      if(__builtin_popcount((unsigned)bm)!=6)continue;
      // Greedy column basis, with independent columns first inside
      // each consecutive block of interchangeable directions.
      bool valid=true;
      for(int i=1;i<m;i++)if(type[i]==type[i-1] &&
          (bm>>i&1) && !(bm>>(i-1)&1)){valid=false;break;}
      if(!valid)continue;
      int nf=0,np=0;
      for(int i=0;i<m;i++){
        if(bm>>i&1)fr[nf++]=i;else pv[np++]=i;
      }
      int sym=0,b=0;
      for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,b++)
        if(type[fr[i]]==type[fr[j]])sym|=1<<b;
      for(int x=0;x<2187;x++){
        int idx=digs[x][6];
        for(int i=0;i<6;i++)idx+=pw[fr[i]]*digs[x][i];
        fi[x]=idx;
      }
      for(int d=0;d<k;d++){
        cand[d].clear();
        for(int x=0;x<2187;x++){
          if(!g[pw[pv[d]]+fi[x]])continue;
          bool fit=true;
          for(int i=5;i>=0 && fr[i]>pv[d];i--)
            if(digs[x][i]){fit=false;break;}
          if(fit)cand[d].push_back(x);
        }
        if(cand[d].empty()){valid=false;break;}
      }
      if(!valid)continue;
      int r=extend(0,sym,{{0,0}});
      if(r)return r;
    }
    return 0;
  }
};
extern "C" int solve(int m,const unsigned char*g,const int*t,
                     int*a,long long budget,long long*work){
  Search s;s.m=m;s.g=g;s.type=t;s.answer=a;s.budget=budget;
  int r=s.run();*work=s.work;return r;
}
'''
tmp=tempfile.TemporaryDirectory()
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "no local C++ compiler"
lib=os.path.join(tmp.name,"kernel.so")
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",lib],
               input=src,text=True,check=True)
so=C.CDLL(lib)
so.init()
so.solve.argtypes=[C.c_int,C.c_void_p,C.c_void_p,C.c_void_p,C.c_longlong,
                   C.POINTER(C.c_longlong)]
so.solve.restype=C.c_int

U=np.uint64
F=(1<<48)-1
L=tuple((1+(1<<16)+(1<<32))*((1<<(16-j))-1) for j in range(16))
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
        u=(v&L[j])<<j
        w|=((u<<(16*t))&F)|(u>>(48-16*t))
    return w

@lru_cache(55)
def prefix(xs,cut):
    if not xs: return np.ones(1,dtype=U)
    x=xs[-1]; v=prefix(xs[:-1],cut); rows=[]
    for d in range(3):
        w=np.zeros_like(v)
        for j,t in opts(x,d,cut):
            u=(v&U(L[j]))<<U(j)
            w|=((u<<U(16*t))&U(F))|(u>>U(48-16*t))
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

def shapes(S):
    weights=sorted(S)
    for a,b in product([i for i in weights if i%2],repeat=2):
        rem=Counter(S); rem[a]-=1; rem[b]-=1
        if min(rem.values())<0: continue
        uv=[(k,i,j) for i in weights for j in weights for k in ("D","S")
            if (k=="S" or i>=j) and rem[i] and rem[j]]
        def walk(idx,ds):
            R=len(ds)+sum(rem.values())
            if R<12: return
            if R==12:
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
def geom(m):
    Z=np.indices((3,)*m,dtype=np.int8).reshape(m,-1).T
    P=3**np.arange(m-1,-1,-1,dtype=np.int32)
    return Z,P,(-Z%3)@P

def allowed(ins,ext,cut):
    m=len(ins); Z,P,neg=geom(m)
    coeff=np.array([ct(x)[0] for x in ins],dtype=np.int8)
    out=sum(ct(x)[0]!=0 for x in ext)
    off=sum(ct(x)[1] for x in ins+ext)%3
    assert out or not coeff.any()
    A=prefix(ins,False)
    if cut: B=prefix(ins,True)
    good=np.ones((len(Z),3),dtype=bool)
    for q in range(3) if out else (0,):
        d=(Z+q*coeff)%3; idx=d@P
        good[np.count_nonzero(d,axis=1)+(out if q else 0)<3]=False
        a=A[idx]; e=sector(ext,q,False)
        if cut: b=B[idx]; f=sector(ext,q,True)
        for t in range(3):
            n=(q*off-t)%3
            good[:,t]&=(a&(match(e,15,n)|match(e,3,n)))==0
            if cut: good[:,t]&=(b&match(f,6,n))==0
    good &= good[neg][:,[0,2,1]]
    good[0,0]=True
    return good

def solve(g,ins,budget):
    ids={x:i for i,x in enumerate(sorted(set(ins)))}
    ts=np.array([ids[x] for x in ins],np.int32)
    a=np.full(32,-1,dtype=np.int32); work=C.c_longlong()
    g=np.ascontiguousarray(g,dtype=np.uint8)
    r=so.solve(len(ins),g.ctypes.data,ts.ctypes.data,a.ctypes.data,budget,C.byref(work))
    return r,a,work.value

def order(xs):
    a=sorted(xs,key=lambda x:(x[1]+x[2],min(x[1:]),x),reverse=True)
    nz=[i for i,x in enumerate(a) if ct(x)[0]]
    if nz: a.append(a.pop(nz[-1]))
    return tuple(a),bool(nz)

def digits(n,k):
    return [(n//3**i)%3 for i in range(k-1,-1,-1)]

def certificate(v,xs,m,a):
    R=len(xs); p=np.zeros((R,6),int); h=np.zeros(R,int)
    p[a[:6]]=np.eye(6,dtype=int)
    for j in range(m-6):
        i,x=a[6+2*j:8+2*j]
        d=digits(int(x),7)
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
    for g in S:
        dp[1:]+=np.roll(dp[:-1],g,axis=tuple(range(1,8)))
    N=int(dp[(15,)+(0,)*7])
    print("full lift: S multiplicities",sorted(Counter(S).items()),"indexed N15",N,flush=True)
    assert N==0

# Cross-check native row-space enumeration on small exact planted kernels:
# the graph consisting ONLY of a linear subspace admits the requested
# dimension iff its projected dimension is at least m-6.
rng=np.random.default_rng(413)
for m in (8,9):
    for dim in (m-7,m-6):
        for trial in range(4):
            Z,P,_=geom(m)
            # Equal-type symmetry is used only for invariant predicates.
            ins=tuple(("test",i,0) for i in range(m))
            M=np.zeros((dim,m+1),np.int16)
            M[:,:dim]=np.eye(dim,dtype=np.int16)
            M[:,dim:]=rng.integers(0,3,size=(dim,m+1-dim))
            M[:,:m]=M[:,rng.permutation(m)]
            words=(np.array(list(product(range(3),repeat=dim)))@M)%3
            g=np.zeros((3**m,3),bool)
            g[words[:,:m]@P,words[:,-1]]=True
            r,_,_=solve(g,ins,10000000)
            assert r==int(dim==m-6)

stats=Counter(); unresolved=[]; work=Counter()
for spec,S in enumerate(spectra):
    for v,xs in shapes(S):
        stats[spec,"profiles"]+=1
        if not root(v,xs,spec!=0): continue
        stats[spec,"post-root"]+=1
        a,c=order(xs); last=len(a)-int(c)
        for m in range(7,last+1):
            ins=a[:m]; ext=(v,)+a[m:]
            g=allowed(ins,ext,spec!=0)
            r,sol,w=solve(g,ins,30000000)
            stats[m,r]+=1; work[m]+=w
            if r==0: break
            if r==1 and m==last:
                certificate(v,a,m,sol)
        else:
            unresolved.append((spec,v,xs,r))
    print("spectrum",spec,"profiles",stats[spec,"profiles"],"post-root",stats[spec,"post-root"],
          "elapsed",round(monotonic()-start,1),flush=True)
print("R=12, columns m / excluded / admits / budget / membership work")
for m in range(7,13):
    print(m,stats[m,0],stats[m,1],stats[m,-1],work[m])
print("unresolved",len(unresolved),"first",unresolved[:1])
tmp.cleanup()
```
