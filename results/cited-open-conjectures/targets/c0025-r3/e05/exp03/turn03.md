```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from fractions import Fraction
from math import lcm, prod
import numpy as np
import ctypes, subprocess, shutil, time, zlib, base64
from sympy.combinatorics import Permutation, PermutationGroup

start = time.monotonic()
tmp = TemporaryDirectory(prefix="suzuki-", dir=".")
wd = Path(tmp.name).resolve()
rng = np.random.default_rng(20261202)
def log(*a): print(*a, flush=True)
def packed(a):
    return base64.b85encode(zlib.compress(np.asarray(a,dtype="<u2").tobytes(),9)).decode()

def mul(x,y):
    v=0
    while y:
        if y&1: v ^= x
        y>>=1; x<<=1
        if x&16: x^=19
    return v
M=[[mul(i,j) for j in range(16)] for i in range(16)]
bar=[M[M[i][i]][M[i][i]] for i in range(16)]
pts=[(1,x,y) for x in range(16) for y in range(16)]+[(0,1,x) for x in range(16)]+[(0,0,1)]
def ip(a,b): return M[a[0]][bar[b[0]]] ^ M[a[1]][bar[b[1]]] ^ M[a[2]][bar[b[2]]]
iso=[p for p in pts if not ip(p,p)]; non=[p for p in pts if ip(p,p)]
polar=[sum(1<<j for j,q in enumerate(iso) if not ip(p,q)) for p in non]
orth=[{j for j,q in enumerate(non) if not ip(p,q)} for p in non]
blocks=[polar[i]|polar[j]|polar[k] for i in range(len(non)) for j in sorted(orth[i])
        if i<j for k in sorted(orth[i]&orth[j]) if j<k]
A=np.array([[(b&c).bit_count()==3 for c in blocks] for b in blocks],dtype=np.uint8)
N=np.flatnonzero(A[0]); B=A[np.ix_(N,N)]
assert len(N)==100 and A.shape==(416,416)
def automorphisms(X):
    n=len(X)
    adj=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in X]
    def refine(parts,queue):
        while queue:
            s,t=queue.pop()
            sm=sum(1<<i for i in s); tm=sum(1<<i for i in t)
            nxt=[]
            for l,r in parts:
                if len(l)==1:
                    if (adj[l[0]]&sm).bit_count()!=(adj[r[0]]&tm).bit_count(): return
                    nxt.append((l,r)); continue
                dl={}; dr={}
                for i in l: dl.setdefault((adj[i]&sm).bit_count(),[]).append(i)
                for i in r: dr.setdefault((adj[i]&tm).bit_count(),[]).append(i)
                if dl.keys()!=dr.keys() or any(len(v)!=len(dr[j]) for j,v in dl.items()): return
                if len(dl)==1: nxt.append((l,r)); continue
                subs=[(dl[j],dr[j]) for j in sorted(dl)]
                nxt.extend(subs)
                big=max(range(len(subs)),key=lambda i:len(subs[i][0]))
                queue.extend(subs[:big]+subs[big+1:])
            parts=nxt
        return parts
    def split(parts,i,a,b):
        l,r=parts[i]; one=([a],[b])
        return refine(parts[:i]+[one,([u for u in l if u!=a],[u for u in r if u!=b])]+parts[i+1:],[one])
    def choose(parts):
        return min((i for i,p in enumerate(parts) if len(p[0])>1),
                   key=lambda i:len(parts[i][0]),default=None)
    def iso_map(parts):
        if parts is None: return
        i=choose(parts)
        if i is None:
            p=np.empty(n,dtype=np.int16)
            for l,r in parts: p[l[0]]=r[0]
            if np.array_equal(X,X[np.ix_(p,p)]): return p
            return
        l,r=parts[i]
        for b in r:
            p=iso_map(split(parts,i,l[0],b))
            if p is not None: return p
    def stab(parts):
        i=choose(parts)
        if i is None: return [],1
        l,r=parts[i]; a=l[0]
        gs,order=stab(split(parts,i,a,a)); reached={a}
        for b in r:
            if b in reached: continue
            p=iso_map(split(parts,i,a,b))
            if p is None: continue
            gs.append(p); todo=list(reached)
            while todo:
                u=todo.pop()
                for g in gs:
                    v=int(g[u])
                    if v not in reached: reached.add(v); todo.append(v)
        return gs,order*len(reached)
    return stab([(list(range(n)),list(range(n)))])

# The search writes a conjugator as a product of stabilizer transversals.
# If its current prefix is p, each prescribed image of u must still lie
# in p(orbit(u)) for the remaining stabilizer. Whole x-cycles prescribe
# images from p(x^j b)=y^j p(b). An accepted leaf verifies the full equality.
src=r'''
#include <algorithm>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
using P=vector<int16_t>;
struct Level{int b; vector<P> t,inv; P lab;};
struct Engine{
 int n; vector<Level> L; P e;
 Engine(int n):n(n),e(n){iota(e.begin(),e.end(),0);}
 void init(){
  P lab=e;
  for(int i=int(L.size())-1;i>=0;--i){
   auto &s=L[i]; s.lab=lab; P par=e;
   auto root=[&](int a){while(par[a]!=a){par[a]=par[par[a]];a=par[a];}return a;};
   for(auto &t:s.t)for(int a=0;a<n;++a)par[root(lab[a])]=root(lab[t[a]]);
   for(auto &a:lab)a=root(a);
  }
 }
 const int16_t *x,*y; vector<P> cyc; P len;
 bool solve(int i,const P&p,const P&v,const vector<pair<int,int>>& old){
  if(i==int(L.size())){
   for(int a=0;a<n;++a)if(p[x[a]]!=y[p[a]])return false;
   return true;
  }
  for(int j=0;j<int(L[i].t.size());++j)if(branch(i,j,p,v,old))return true;
  return false;
 }
 bool branch(int i,int j,const P&p,const P&v,const vector<pair<int,int>>& old){
  auto&s=L[i]; auto&t=s.t[j]; auto&h=s.inv[j]; auto&lab=s.lab;
  int b=p[t[s.b]];
  if(len[b]!=(int)cyc[i].size())return false;
  for(auto pr:old)if(lab[h[v[pr.second]]]!=lab[pr.first])return false;
  for(int a:cyc[i]){if(lab[h[v[b]]]!=lab[a])return false; b=y[b];}
  vector<pair<int,int>> now=old;
  b=p[t[s.b]];
  for(int a:cyc[i]){now.push_back({a,b});b=y[b];}
  P q(n),w(n);
  for(int a=0;a<n;++a){q[a]=p[t[a]]; w[q[a]]=a;}
  return solve(i+1,q,w,now);
 }
 long long test(const int16_t *X,const int16_t *Y,bool cent){
  x=X;y=Y;len.assign(n,0);cyc.clear();
  for(int a=0;a<n;++a)if(!len[a]){
   int b=a,k=0;do{++k;b=y[b];}while(b!=a);
   do{len[b]=k;b=y[b];}while(b!=a);
  }
  for(auto&s:L){P c;int b=s.b;do{c.push_back(b);b=x[b];}while(b!=s.b);cyc.push_back(c);}
  vector<pair<int,int>> old;
  if(!cent)return solve(0,e,e,old);
  long long ans=1;
  for(int i=0;i<int(L.size());++i){
   int k=0;
   for(int j=0;j<int(L[i].t.size());++j)k+=branch(i,j,e,e,old);
   ans*=k;
   for(int a:cyc[i])old.push_back({a,a});
  }
  return ans;
 }
};
extern "C" {
void* make(int n){return new Engine(n);}
void add(void*ptr,int b,int k,const int16_t *data){
 auto*g=(Engine*)ptr;Level s;s.b=b;
 for(int j=0;j<k;++j){
  P p(data+j*g->n,data+(j+1)*g->n),v(g->n);
  for(int a=0;a<g->n;++a)v[p[a]]=a;
  s.t.push_back(p);s.inv.push_back(v);
 }g->L.push_back(s);
}
void ready(void*p){((Engine*)p)->init();}
long long test(void*p,const int16_t *x,const int16_t*y,int c){return ((Engine*)p)->test(x,y,c);}
}
'''
(wd/"s.cpp").write_text(src)
subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                str(wd/"s.cpp"),"-o",str(wd/"s.so")],check=True)
lib=ctypes.CDLL(str(wd/"s.so")); ptr=ctypes.c_void_p; ci=ctypes.c_int
lib.make.argtypes=[ci]; lib.make.restype=ptr
lib.add.argtypes=[ptr,ci,ci,ptr]; lib.ready.argtypes=[ptr]
lib.test.argtypes=[ptr,ptr,ptr,ci]; lib.test.restype=ctypes.c_longlong

def make_group(X,size):
    aut,total=automorphisms(X); assert total==2*size
    n=len(X); e=np.arange(n,dtype=np.int16); gs=[]
    def word():
        p=e
        for i in rng.integers(len(aut),size=22): p=p[aut[i]]
        return p
    while True:
        a,b=word(),word()
        gs.append(a[b[np.argsort(a)[np.argsort(b)]]].astype(np.int16))
        if len(gs)<2: continue
        grp=PermutationGroup([Permutation(g.tolist()) for g in gs])
        if grp.order()==size: break
    T=[np.array([p.array_form for p in tr.values()],dtype=np.int16) for tr in grp.basic_transversals]
    return np.array(gs),grp.base,T

def cycledata(p):
    n=len(p); used=bytearray(n); cs=[]
    for a in range(n):
        if used[a]:continue
        c=[]; b=a
        while not used[b]:
            used[b]=1;c.append(b);b=int(p[b])
        cs.append(c)
    return cs
def classify(name,X,size,base,T,limit):
    n=len(X); e=np.arange(n,dtype=np.int16)
    eng=lib.make(n)
    for b,t in zip(base,T):lib.add(eng,int(b),len(t),t.ctypes.data)
    lib.ready(eng)
    reps=[e]; cen=[size]; mass=1; known={}; startc=time.monotonic()
    def consider(p):
        nonlocal mass
        cs=cycledata(p); o=lcm(*map(len,cs))
        if o==1:return
        key=(tuple(sorted(Counter(map(len,cs)).items())),int(X[e,p].sum()))
        matches=known.setdefault(key,[])
        for j in matches:
            if lib.test(eng,p.ctypes.data,reps[j].ctypes.data,0):return
        c=lib.test(eng,p.ctypes.data,p.ctypes.data,1)
        assert c and size%c==0
        matches.append(len(reps));reps.append(p.copy());cen.append(c);mass+=size//c
        log(name,"rep",len(reps)-1,"order",o,"C",c,"fix",int((p==e).sum()),"left",size-mass)
        assert mass<=size
    for it in range(100000):
        p=e
        for t in T:p=p[t[rng.integers(len(t))]]
        cs=cycledata(p); o=lcm(*map(len,cs))
        w=e
        for k in range(1,o):
            w=w[p]
            if o%k==0 or (it<30 and k==o-1): consider(w)
        if mass==size or time.monotonic()-startc>limit:break
    z=[(i,lcm(*map(len,cycledata(p))),c) for i,(p,c) in enumerate(zip(reps,cen)) if not np.any(p==e)]
    D=sum(size//c for _,_,c in z)
    log(name,"accounted",mass,"/",size,"zero (index,order,C)",z,"D counted",D,
        "fraction",Fraction(D,size),"margin",325*D-89*size)
    return reps,cen,mass

for name,X,size in [("J2",B,604800),("G24",A,251596800)]:
    gs,base,T=make_group(X,size)
    log(name,"generator array",gs.shape,packed(gs),"base",base,"elapsed",int(time.monotonic()-start))
    reps,cen,mass=classify(name,X,size,base,T,25 if name=="J2" else 85)

e=np.arange(416,dtype=np.int16)
t=next((x for x,c in zip(reps,cen) if c==61440 and np.array_equal(x[x],e)),None)
assert t is not None, "missing long-root representative"
orb=[t]; idx={t.tobytes():0}
for x in orb:
    for g,v in zip(gs,np.argsort(gs,axis=1)):
        y=g[x[v]];key=y.tobytes()
        if key not in idx:idx[key]=len(orb);orb.append(y)
assert len(orb)==4095
R=np.array(orb)
comm=np.flatnonzero((R[:,t]==t[R]).all(axis=1)); Rc=R[comm]
partners=[i for i in comm if i!=0 and (t[R[i]]).tobytes() in idx and (Rc[:,R[i]]==R[i][Rc]).all()]
log("root fixed",int((t==e).sum()),"commuting",len(comm),"central partners",partners)
assert len(partners)==2
block=np.any(R[[0]+partners]==e,axis=0)
F=[block]; lookup={block.tobytes():0}
invs=np.argsort(gs,axis=1)
for z in F:
    for v in invs:
        b=z[v];k=b.tobytes()
        if k not in lookup:lookup[k]=len(F);F.append(b)
F=np.array(F,dtype=np.int16)
log("far blocks",F.shape,"size",F[0].sum(),"intersection frequencies",Counter((F@F[0]).tolist()))
if F.shape==(1365,416) and F[0].sum()==96:
    I=F@F.T
    freq=Counter(I[0].tolist())
    val=next(v for v,k in freq.items() if k==320)
    C=(I==val)
    S=np.zeros((1782,1782),dtype=np.int16)
    S[0,1:417]=1; S[1:417,0]=1; S[1:417,1:417]=A
    S[417:,1:417]=F; S[1:417,417:]=F.T; S[417:,417:]=C
    # G2(4) has three vertex orbits and preserves S, so three rows suffice.
    for i in [0,1,417]:
        assert np.array_equal(S@S[i],np.where(np.arange(1782)==i,416,np.where(S[i],100,96)))
    fix=[1+int(np.sum(p==e))+int(np.sum(np.all(F[:,p]==F,axis=1))) for p in reps]
    log("Suz fixed counts indexed by the G24 reps",fix)
    if mass==size:
        assert sum(Fraction(f,c) for f,c in zip(fix,cen))==3
        delta=1-sum(Fraction(1,c*f) for c,f in zip(cen,fix))
        order=1782*size; D=delta*order
        assert D.denominator==1
        log("Suz stabilizer weighting","degree",fix[0],"D",D,"order",order,"delta",delta,
            "margin",325*D-89*order)
log("elapsed",int(time.monotonic()-start))
```
