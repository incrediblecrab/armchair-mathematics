```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct, shutil, subprocess, time, hashlib
import numpy as np
from scipy.spatial import ConvexHull, QhullError
from scipy.optimize import linprog

start=time.monotonic()
def tabs(a,b,c,cap=None):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return []
    boxes=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); out=[]
    def visit(k):
        if k==len(boxes):
            out.append(tuple(tuple(u[l:]) for u,l in zip(grid,a))); return
        i,j=boxes[k]; lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if len(out)==cap: return
    visit(0); return out

def mask(s): return sum(1<<(j-1) for j in s)
def bits(x):
    while x: t=x&-x; yield t.bit_length()-1; x^=t
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
def orb(p): return set(permutations(p))|set(permutations(rev[m] for m in p))
H=[]; coeff={}
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    L={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                n=len(tabs(P[i],P[j],P[k]))
                if not n: continue
                l=tuple(9-x for x in k[::-1])
                for a,b in ([(i,j)] if i==j else [(i,j),(j,i)]):
                    coeff[mask(a),mask(b),mask(l)]=n
                    if n==1: H.append(L[a]+L[b]+L[l])
H=np.array(H,dtype=np.int16)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in b) for b in B]
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
ac=np.zeros_like(D)
for m,b in enumerate(B): ac[m,D[m]!=0]=[x+y for x,y in zip(b,b[1:])]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
V=[ac@H[:,7*k:7*k+7].T for k in range(3)]
pool=[p for p in pats if sum(m.bit_count() for m in p)>=12 and
      (V[0][p[0]]+V[1][p[1]]+V[2][p[2]]).min()>0]
assert len(pool)==6204
cat=set()
for v,n in coeff.items():
    if n!=1: continue
    for s,m in enumerate(v):
        for j in range(7):
            if (m>>j)&3!=1: continue
            t=list(v); t[s]=m+(1<<j); x=[0]*21
            for k,h in enumerate(t):
                for i in range(7):
                    if h>>i&3==2:
                        u=t.copy(); u[k]=h-(1<<i)
                        x[7*k+i]=coeff.get(tuple(u),0)
            if any(x):
                z=tuple(x); cat.add(z)
                cat.add(sum((z[7*i:7*i+7][::-1] for i in range(3)),()))
F0=np.vstack((H,np.eye(21,dtype=np.int16))); w0=np.tile(np.arange(1,8),3)
def refresh():
    global G0,masks,active
    G0=np.array(sorted(cat),dtype=np.int16)
    masks=(G0!=0).astype(np.int32)@(1<<np.arange(21,dtype=np.int32))
    active=np.empty((len(G0),len(F0)),dtype=bool)
    for i in range(0,len(G0),128):
        sl=G0[i:i+128]@F0.T
        assert sl.min()>=0 and not np.any(G0[i:i+128]@w0%8)
        active[i:i+128]=sl==0
refresh()
good=set()
for i,x in enumerate(G0):
    a=x!=0; g=gcd(*map(int,x))
    if g!=8//gcd(8,int(w0@(x//g))): continue
    T=H[active[i,:len(H)]][:,a]
    if len(T)>=sum(a)-1 and np.linalg.matrix_rank(T)==sum(a)-1: good.add(tuple(map(int,x)))
cat=good;refresh()

# Native simplex traversal. Across a shared facet, update the exact
# adjugate by a single-row replacement; only the root needs inversion.
src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <unordered_map>
#include <set>
#include <cstdint>
#include <cstring>
using namespace std;
using P=array<unsigned char,16>;
using ll=long long;
struct Engine {
 int d,n,nf,ns; const int *G,*Z,*A,*S,*az,*cols;
 int *hist,*example;
 uint64_t &hash;
 vector<vector<int>> sl;
 set<P> closed,strict;
 int lr(const P &x){
  int w[3][8]={},sz[3]={},den=0,ord[3]={0,1,2};
  for(int j=0;j<d;j++)for(int k=0;k<=cols[j]%7;k++){
    w[cols[j]/7][k]+=x[j]; sz[cols[j]/7]++; sz[cols[j]/7]+=x[j]-1; den+=x[j];
  }
  if(den%8)return -1;
  stable_sort(ord,ord+3,[&](int a,int b){return sz[a]>sz[b];});
  int *a=w[ord[0]],*b=w[ord[2]],*c=w[ord[1]],nu[8],used[8]={};
  vector<pair<int,int>> cells; vector<vector<int>> grid(8);
  for(int i=0;i<8;i++){
   nu[i]=den/8-c[7-i]; if(nu[i]<a[i])return -1;
   grid[i].resize(nu[i]);for(int j=nu[i]-1;j>=a[i];j--)cells.push_back({i,j});
  }
  int count=0;
  auto visit=[&](auto &self,int k)->void{
   if(k==(int)cells.size()){
    if(count<4)for(auto z:cells){hash^=grid[z.first][z.second];hash*=1099511628211ULL;}
    count++;return;
   }
   int i=cells[k].first,j=cells[k].second,lo=i?grid[i-1][j]+1:1;
   int hi=j+1<nu[i]?grid[i][j+1]:i+1;
   for(int t=lo-1;t<hi && count<10;t++)if(used[t]<b[t] && (!t||used[t]<used[t-1])){
    used[t]++;grid[i][j]=t+1;self(self,k+1);used[t]--;
   }
  };
  visit(visit,0);return count;
 }
 int run(int det0,const int *T0){
  vector<uint64_t> tag(n);
  uint64_t rng=71237198;
  for(auto &t:tag){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;t=rng;}
  unordered_map<uint64_t,int> edge;
  vector<int> adj(ns*d,-1);
  int nw=(nf+63)/64;vector<uint64_t> tight(n*nw);
  for(int i=0;i<n;i++)for(int j=0;j<nf;j++){
   int s=0;for(int k=0;k<d;k++)s+=G[i*d+k]*A[j*d+k];
   if(s<0)return -8;if(!s)tight[i*nw+j/64]|=1ULL<<(j%64);
  }
  for(int i=0;i<ns;i++){
   const int *v=S+i*d;uint64_t total=0;for(int j=0;j<d;j++)total^=tag[v[j]];
   for(int j=0;j<d;j++){
    uint64_t key=total^tag[v[j]];auto ins=edge.emplace(key,i*d+j);
    if(ins.second)continue;
    int o=ins.first->second;if(adj[o]!=-1)return -9;
    const int *u=S+(o/d)*d;
    for(int k=0,l=0;k<d;k++)if(k!=j){
     if(l==o%d)l++;if(v[k]!=u[l++])return -10;
    }
    adj[o]=i*d+j;adj[i*d+j]=o;
   }
  }
  for(int ij=0;ij<ns*d;ij++)if(adj[ij]<0){
   const int *v=S+(ij/d)*d; bool ok=false;
   for(int a=0;a<nw&&!ok;a++){
    uint64_t t=~0ULL;
    for(int k=0;k<d&&t;k++)if(k!=ij%d)t&=tight[v[k]*nw+a];
    ok=t!=0;
   }
   if(!ok)return -1;
  }
  for(int i=0;i<n;i++){P x{};for(int j=0;j<d;j++)x[j]=G[i*d+j];closed.insert(x);}
  vector<char> seen(ns);int visited=0;
  struct Job {int i,h;array<int,256>T;};
  vector<Job> stack(1);stack.back().i=0;stack.back().h=det0;
  copy_n(T0,d*d,stack.back().T.begin());seen[0]=1;
  while(!stack.empty()){
   Job q=stack.back();stack.pop_back();visited++;
   int h=q.h;auto T=q.T.data();auto v=S+q.i*d;
   bool open[16];
   for(int k=0;k<d;k++){
    ll z=0;for(int l=0;l<d;l++)z+=(ll)az[l]*T[l*d+k];
    if(!z)for(int l=0;l<d&&!z;l++)z=T[l*d+k];
    open[k]=z>0;
   }
   auto point=[&](const P &r)->bool{
    P a{},b{};
    for(int j=0;j<d;j++){
     int z=0,s=0;
     for(int k=0;k<d;k++){
      int g=G[v[k]*d+j];z+=g*r[k];if(open[k]&&!r[k])s+=g;
     }
     if(z%h || z/h+s>255)return false;
     a[j]=z/h;b[j]=z/h+s;
    }
    if(h!=1)closed.insert(a);strict.insert(b);return true;
   };
   P zero{};if(!point(zero))return -11;
   if(h!=1){
    if(h>255)return -12;
    vector<P> list{zero};set<P> known{zero};
    for(size_t t=0;t<list.size();t++)for(int i=0;i<d;i++){
     P u{};for(int k=0;k<d;k++)u[k]=((T[i*d+k]%h+h)+list[t][k])%h;
     if(known.insert(u).second){if(!point(u))return -11;list.push_back(u);}
    }
    if((int)list.size()!=h)return -13;
   }
   for(int k=0;k<d;k++){
    int b=adj[q.i*d+k];if(b<0)continue;
    int child=b/d,kk=b%d,other=S[b];if(seen[child])continue;
    int a[16]={};
    for(int j=0;j<d;j++)for(int l=0;l<d;l++)a[j]+=Z[other*d+l]*T[l*d+j];
    if(a[k]>=0)return -14;
    if(-a[k]>255)return -12;
    Job nxt;nxt.i=child;nxt.h=-a[k];
    for(int l=0;l<d;l++){
     int old=0;
     for(int j=0;j<d;j++){
      if(j==kk){nxt.T[l*d+j]=-T[l*d+k];continue;}
      if(old==k)old++;
      ll z=(ll)a[old]*T[l*d+k]-(ll)a[k]*T[l*d+old];old++;
      if(h!=1){if(z%h)return -15;z/=h;}
      if(abs(z)>1000000)return -16;nxt.T[l*d+j]=z;
     }
    }
    seen[child]=1;stack.push_back(nxt);
   }
  }
  if(visited!=ns)return -17;
  P zero{};closed.erase(zero);
  vector<P> cg(closed.begin(),closed.end());
  auto sum=[&](P x){int s=0;for(int j=0;j<d;j++)s+=x[j];return s;};
  sort(cg.begin(),cg.end(),[&](P a,P b){return sum(a)<sum(b);});
  auto score=[&](P x){vector<int> s(nf);for(int i=0;i<nf;i++)
   for(int j=0;j<d;j++)s[i]+=A[i*d+j]*x[j];return s;};
  auto below=[&](const vector<int>&s,int margin){
   for(auto &a:sl){int i=0;while(i<nf&&a[i]+margin<=s[i])i++;if(i==nf)return true;}return false;
  };
  for(P x:cg){auto s=score(x);if(!below(s,0))sl.push_back(move(s));}
  int best=11;
  for(P x:strict){
   auto s=score(x);if(*min_element(s.begin(),s.end())<=0)return -18;
   if(below(s,1))continue;
   for(int j=0;j<d;j++){hash^=x[j];hash*=1099511628211ULL;}
   int z=lr(x);if(z<0)return -19;hist[z]++;
   if(z<best){best=z;for(int j=0;j<d;j++)example[j]=x[j];}
  }
  return best;
 }
};
extern "C" int check(int d,int n,int nf,int ns,const int*G,const int*Z,const int*A,const int*S,
 const int*az,const int*cols,int h,const int*T,int*hist,int*ex,uint64_t*hash){
 Engine e{d,n,nf,ns,G,Z,A,S,az,cols,hist,ex,*hash};return e.run(h,T);}
'''

class Limit(Exception):pass
def maximal(fs):
    a=[]
    for f in sorted(set(fs),key=int.bit_count,reverse=True):
        if not any(f&g==f for g in a): a.append(f)
    return a
def init(p):
    mask=p[0]|(p[1]<<7)|(p[2]<<14); cols=list(bits(mask)); d=len(cols)
    ix=np.flatnonzero((masks&mask)==masks)
    G=G0[ix][:,cols].astype(np.int32)
    F=np.vstack((H[:,cols],np.eye(d,dtype=np.int16)))
    z=active[ix][:,np.r_[np.arange(len(H)),len(H)+np.array(cols)]]
    ix2=np.flatnonzero((z.sum(axis=0)>=d-1)&~z.all(axis=0))
    c=np.ascontiguousarray(np.packbits(z[:,ix2].T,axis=1,bitorder="little"))
    _,idx=np.unique(c.view(np.dtype((np.void,c.shape[1]))).ravel(),return_index=True)
    fs={int.from_bytes(c[i].tobytes(),"little"):ix2[i] for i in idx}
    facets=maximal(fs)
    return cols,G,F,facets,np.array([F[fs[f]] for f in facets],dtype=np.int32)

def complete(p,data):
    cols,G,F,facets,A=data;d=len(cols)
    order=sorted(range(len(G)),key=lambda i:-sum((f>>i)&1 for f in facets))
    @lru_cache(None)
    def triang(f,k):
        if f.bit_count()==k:return [tuple(bits(f))]
        v=next(i for i in order if f>>i&1)
        children=maximal(g for a in facets if (g:=f&a)!=f and g.bit_count()>=k-1)
        out=[]
        for g in children:
            if not (g>>v)&1:out.extend(tuple(sorted((v,)+s)) for s in triang(g,k-1))
            if len(out)>65000:raise Limit("simplex budget")
        return out
    sims=np.array(triang((1<<len(G))-1,d),dtype=np.int32)
    triang.cache_clear()
    if not len(sims):raise Limit("no simplex")
    w=np.array(cols)%7+1;j=next(j for j in range(d) if w[j]%2)
    wn=(w*pow(int(w[j]),-1,8))%8
    Z=G.copy();Z[:,j]=(G@wn)//8
    az=np.concatenate([ac[m][D[m]!=0] for m in p]).astype(np.int32)
    assert np.all(G@wn%8==0) and int(az@wn)%8==0
    az[j]=int(az@wn)//8
    Y=Z[sims[0]];h=abs(round(float(np.linalg.det(Y))))
    if not h:raise Limit("singular proposal")
    T=np.rint(h*np.linalg.inv(Y)).astype(np.int32)
    assert np.array_equal(Y.astype(np.int64)@T,h*np.eye(d,dtype=np.int64))
    # Verify the root lattice index independently by integer Bareiss.
    M=Y.tolist();den=1
    for i in range(d-1):
        if not M[i][i]:
            k=next(k for k in range(i+1,d) if M[k][i])
            M[k],M[i]=M[i],M[k]
        piv=M[i][i]
        for k in range(i+1,d):
            for l in range(i+1,d):M[k][l]=(piv*M[k][l]-M[k][i]*M[i][l])//den
        den=piv
    assert abs(M[-1][-1])==h
    hist=np.zeros(11,dtype=np.int32);ex=np.zeros(d,dtype=np.int32)
    ck=ct.c_uint64(14695981039346656037)
    arg=lambda x:np.ascontiguousarray(x,dtype=np.int32)
    ret=fn(d,len(G),len(A),len(sims),*map(arg,(G,Z,A,sims,az,cols)),h,arg(T),hist,ex,ct.byref(ck))
    if ret<0:raise Limit(ret)
    assert ret<11 and ret==np.flatnonzero(hist)[0] and (F@ex).min()>0
    return hist,tuple(map(int,ex)),ck.value

# If the proposed fan has a hole, expose missing rays by optimizing a
# facet of the PROPOSED hull over the actual Horn cone. Reconstructed
# rays must pass all exact feasibility tests; only a subsequent complete
# simplex-boundary certificate is counted.
def augment(data):
    cols,G,F,facets,A=data;d=len(cols)
    Q=G/G.sum(axis=1)[:,None]; hull=ConvexHull(Q[:,:-1])
    dirs={}
    for eq,sim in zip(hull.equations,hull.simplices):
        k=sim[0]
        if np.any(np.all(A@G[sim].T==0,axis=1)):continue
        normal=np.r_[eq[:-1],0]+eq[-1]
        dirs[tuple(np.round(normal,8))]=normal
        if len(dirs)>=12:break
    extra=set()
    for normal in dirs.values():
        sub=A.astype(float)
        for _ in range(16):
            res=linprog(-normal,A_ub=-sub,b_ub=np.zeros(len(sub)),A_eq=np.ones((1,d)),
                        b_eq=[1],bounds=(0,None),method="highs")
            if not res.success: break
            v=F@res.x;neg=np.flatnonzero(v < -1e-8)
            if len(neg):sub=np.vstack((sub,F[neg[np.argsort(v[neg])[:32]]]))
            else:break
        else:continue
        if not res.success or -res.fun<1e-8:continue
        f=[Fraction(float(z)).limit_denominator(5000) for z in res.x]
        den=lcm(*(q.denominator for q in f))
        if den>100000 or sum(f)!=1 or min(f)<0:continue
        x=np.array([int(v*den) for v in f],dtype=np.int64);x//=gcd(*map(int,x))
        x*=8//gcd(8,int((np.array(cols)%7+1)@x))
        if (F@x).min()<0 or max(x)>100:continue
        xx=[0]*21
        for j,k in zip(cols,x):xx[j]=int(k)
        t=tuple(tuple(xx[7*s:7*s+7]) for s in range(3))
        for q in set(permutations(t))|set(permutations(z[::-1] for z in t)):extra.add(sum(q,()))
    added=extra-cat
    if added:cat.update(added);refresh()
    return len(added)

def triple(p,x):
    cols=[7*k+j for k,m in enumerate(p) for j in bits(m)]
    xx=[0]*21
    for j,k in zip(cols,x):xx[j]=k
    W=[tuple(sum(xx[7*i+j:7*i+7]) for j in range(8)) for i in range(3)]
    d,r=divmod(sum(map(sum,W)),8);a,c,b=sorted(W,key=sum,reverse=True)
    assert not r
    return a,b,tuple(d-v for v in c[::-1])

with TemporaryDirectory(prefix="s8_final_") as tmp:
    path=Path(tmp);(path/"hb.cpp").write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++14","-fPIC","-shared",str(path/"hb.cpp"),"-o",str(path/"hb.so")],check=True)
    fn=ct.CDLL(str(path/"hb.so")).check
    arr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    fn.argtypes=[ct.c_int]*4+[arr]*6+[ct.c_int]+[arr]*3+[ct.POINTER(ct.c_uint64)]
    fn.restype=ct.c_int
    # Compare against an earlier complete basis, not just one test point.
    p=(69,77,91);h,ex,ck=complete(p,init(p))
    assert h[9]==6 and h[10]==30 and h.sum()==36,(h,ex)
    small=sorted(p for p in pool if len(orb(p))<12)
    other=sorted((p for p in pool if len(orb(p))==12),
                 key=lambda p:(-sum(m.bit_count() for m in p),-p[0],p))
    totals=Counter();dist=np.zeros(11,dtype=np.int64);fail=[];best=None;bad=[];digest=hashlib.sha256()
    for p in small+other:
        if time.monotonic()-start>266:break
        for attempt in range(5):
            data=init(p)
            try:h,x,ck=complete(p,data)
            except Limit as e:
                if e.args==(-1,) and attempt<4 and time.monotonic()-start<258:
                    try:n=augment(data)
                    except QhullError:n=0
                    if n:
                        print("verified new closed rays",p,n,"catalogue",len(cat),flush=True);continue
                fail.append((p,str(e)));break
            n=len(orb(p));totals[n]+=1;dist+=h
            digest.update(bytes(p)+ck.to_bytes(8,"little"))
            least=int(np.flatnonzero(h)[0])
            if best is None or least<best[0]:
                tr=triple(p,x);tt=tabs(*tr,10);assert len(tt)==least
                best=(least,p,x,tr,tt[:4])
            if least<4:bad.append((p,x,triple(p,x),least))
            break
        if (sum(totals.values())+len(fail))%500==0:
            print("progress",sorted(totals.items()),"failures",len(fail),"seconds",round(time.monotonic()-start,1),flush=True)
        if bad:break
    print("COMPLETE BASES by orbit size",sorted(totals.items()),"HB1 histogram (10 means >=10)",
          [(i,int(n)) for i,n in enumerate(dist) if n],"certificate digest",digest.hexdigest())
    print("uncertified size <=6",[(p,s) for p,s in fail if p in small],"other failures",
          dict(Counter(s for p,s in fail if p not in small)))
    print("weakest",best,"below-four",bad,"elapsed",round(time.monotonic()-start,1))
```
