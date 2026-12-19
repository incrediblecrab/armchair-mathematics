```python
from collections import Counter
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, ctypes as C, subprocess, time
import numpy as np

start = time.monotonic()
N = 495766656000
I = np.arange(276, dtype=np.uint16)
code = [0]
for j in range(12):
    code += [x ^ (0xae3 << j) for x in code]
blocks = sorted(x for x in code if x.bit_count() == 7)
P = np.array([[1-2*((x>>i)&1) for i in range(23)] for x in blocks], dtype=np.int16)
Q = np.ones((276,276), dtype=np.int16)
Q[:23,23:], Q[23:,:23], Q[23:,23:] = P.T, P, (P@P.T-3)//4
np.fill_diagonal(Q,5)
def extend(b):
    b = np.array(b)
    v = np.sign(Q[b[0],b])[:,None] * Q[b]
    tab = {tuple(x*np.sign(x[0])):j for j,x in enumerate(v.T)}
    assert len(tab)==276
    return [tab[tuple(x*np.sign(x[0]))] for x in Q[:23].T]
GS = np.array([extend(b) for b in (
    [(i+1)%23 for i in range(23)], [2*i%23 for i in range(23)],
    [0,1,3,18,21,4,12,11,14,17,7,10,22,13,15,8,16,19,2,9,20,5,6],
    [23,0,180,26,258,35,27,47,242,52,128,45,269,44,189,91,184,141,225,82,168,218,253]
)],dtype=np.uint16)
def word(w):
    a=I
    for ch in w:a=a[GS[ord(ch)-97]]
    return a
def powp(a,k):
    b=I
    while k:
        if k&1:b=b[a]
        a=a[a];k//=2
    return b
def cyc(a):
    s=set(range(276));out=[]
    while s:
        v=min(s);r=[]
        while v in s:r.append(v);s.remove(v);v=int(a[v])
        out.append(r)
    return sorted(out,key=lambda r:(-len(r),r[0]))

cpp=r'''
#include <array>
#include <vector>
#include <numeric>
#include <algorithm>
#include <random>
#include <cstdint>
using namespace std;
const int n=276;
using P=array<uint16_t,n>;using U=uint64_t;
P id(){P p;iota(p.begin(),p.end(),0);return p;}
P mul(const P&a,const P&b){P p;for(int j=0;j<n;j++)p[j]=a[b[j]];return p;}
P inv(const P&a){P p;for(int j=0;j<n;j++)p[a[j]]=j;return p;}
struct DS{array<int,n>a;DS(){iota(a.begin(),a.end(),0);}
 int root(int i){return a[i]==i?i:a[i]=root(a[i]);}
 void join(int i,int j){i=root(i);j=root(j);if(i!=j)a[j]=i;}};
struct L{int b,from=-1,ex=0;array<int,n>pos,orb;vector<P>t,ti;
 vector<array<int,3>>ck;array<short,n>cnt{};vector<int>single;
 L(int x):b(x){pos.fill(-1);pos[b]=0;t.push_back(id());ti.push_back(id());}};
struct E{
 vector<L>ls;vector<P>cg,solutions;P g,h,ans,gp[5],hp[5];array<int,n>gl,hl;
 array<uint8_t,n>mask;bool subset=false,all=false;
 static array<int,n>lens(const P&p){array<int,n>a{};
  for(int i=0;i<n;i++)if(!a[i]){int k=1,j=p[i];while(j!=i){k++;j=p[j];}
   do{a[j]=k;j=p[j];}while(j!=i);}return a;}
 E(const P*gs,int k,U size,const P&x,const P&base):g(x){
  vector<L>tmp;for(int b:base)tmp.emplace_back(b);
  vector<P>pool(gs,gs+k);int np=max(30,2*k);
  while(int(pool.size())<np)pool.push_back(gs[pool.size()%k]);
  mt19937 rnd(713897);P r=id();U prod=1;
  for(int it=0;prod<size && it<200000;it++){
   int i=rnd()%np,j=rnd()%(np-1);if(j>=i)j++;
   P a=(rnd()&1)?inv(pool[j]):pool[j];
   pool[i]=(rnd()&1)?mul(pool[i],a):mul(a,pool[i]);
   r=mul(r,pool[i]);if(it<100)continue;
   P z=r;for(auto &l:tmp){int v=z[l.b];if(v==l.b)continue;int m=l.pos[v];
    if(m<0){m=l.t.size();l.pos[v]=m;l.t.push_back(z);l.ti.push_back(inv(z));
     prod=prod/m*(m+1);break;}
    z=mul(l.ti[m],z);if(z==id())break;}}
  if(prod!=size)throw 1;
  for(auto &l:tmp)if(l.t.size()>1)ls.push_back(move(l));
  gl=lens(g);gp[0]=id();for(int e=1;e<=4;e++)gp[e]=mul(g,gp[e-1]);
  DS d;for(int i=int(ls.size())-1;i>=0;i--){auto &l=ls[i];
   for(const auto&t:l.t)for(int j=0;j<n;j++)d.join(j,t[j]);
   array<int,n>sz{};for(int j=0;j<n;j++){l.orb[j]=d.root(j);sz[l.orb[j]]++;}
   for(int j=0;j<n;j++)if(sz[l.orb[j]]==1){
    l.single.push_back(j);
    for(int e=1;e<=min(4,gl[j]);e++){
     int w=gp[e][j];l.ck.push_back({j,e,l.orb[w]});if(w==l.b){l.from=j;l.ex=e;}}}
   stable_sort(l.ck.begin(),l.ck.end(),[&](const auto&a,const auto&b){
    return sz[a[2]]<sz[b[2]];});}}
 bool dfs(int i,const P&p,const P&pi){
  if(i==int(ls.size())){
   if(subset){for(int j=0;j<n;j++)if(mask[j]!=mask[p[j]])return false;}
   else{for(int j=0;j<n;j++)if(p[g[j]]!=h[p[j]])return false;}
   ans=p;if(all){solutions.push_back(p);return false;}return true;}
  auto &l=ls[i];
  if(subset){
   for(int j:l.single)if(mask[j]!=mask[p[j]])return false;
   array<short,n>ct{};
   for(int j=0;j<n;j++)if(mask[p[j]])ct[l.orb[j]]++;
   if(ct!=l.cnt)return false;
  }else{
   for(const auto&a:l.ck)
    if(l.orb[pi[hp[a[1]][p[a[0]]]]]!=a[2])return false;}
  int b=0,z=l.t.size();if(!subset && l.from>=0){b=l.pos[pi[hp[l.ex][p[l.from]]]];
   if(b<0)return false;z=b+1;}
  for(int k=b;k<z;k++){int v=p[l.t[k][l.b]];
   if(subset?mask[v]!=mask[l.b]:hl[v]!=gl[l.b])continue;
   if(k==0){if(dfs(i+1,p,pi))return true;}
   else if(dfs(i+1,mul(p,l.t[k]),subset?id():mul(l.ti[k],pi)))return true;}
  return false;}
 int conjugators(const P&v,P*out,int cap){
  h=v;hl=lens(h);hp[0]=id();for(int e=1;e<=4;e++)hp[e]=mul(h,hp[e-1]);
  subset=false;all=true;solutions.clear();dfs(0,id(),id());
  if(int(solutions.size())>cap)return -1;
  copy(solutions.begin(),solutions.end(),out);return solutions.size();}
 U stab(const uint8_t*s,const P*known,int nk){
  subset=true;all=false;cg.clear();copy(s,s+n,mask.begin());U c=1;
  for(auto &l:ls){l.cnt.fill(0);for(int j=0;j<n;j++)if(mask[j])l.cnt[l.orb[j]]++;}
  for(int i=int(ls.size())-1;i>=0;i--){auto &l=ls[i];DS d;
   auto add=[&](const P&a){for(int j=0;j<n;j++)d.join(j,a[j]);};
   for(const auto&a:cg)add(a);
   for(int j=0;j<nk;j++){
    bool ok=true;for(int z=0;z<i;z++)if(known[j][ls[z].b]!=ls[z].b){ok=false;break;}
    if(ok){add(known[j]);cg.push_back(known[j]);}}
   vector<int>no;
   for(int k=1;k<int(l.t.size());k++){const P&t=l.t[k];int v=t[l.b];
    if(mask[v]!=mask[l.b]||d.root(v)==d.root(l.b))continue;
    bool skip=false;for(int w:no)if(d.root(w)==d.root(v)){skip=true;break;}
    if(skip)continue;
    if(dfs(i+1,t,id())){cg.push_back(ans);add(ans);}else no.push_back(v);}
   int m=0;for(int j=0;j<n;j++)if(d.root(j)==d.root(l.b))m++;c*=m;}
  return c;}
};
extern "C"{
void* make(const P*gs,int k,U sz,const P*x,const P*b){
 try{return new E(gs,k,sz,*x,*b);}catch(int){return nullptr;}}
void drop(E*t){delete t;}
int conj(E*t,const P*v,P*out,int cap){return t->conjugators(*v,out,cap);}
U stab(E*t,const uint8_t*s,const P*k,int nk){return t->stab(s,k,nk);}
int ng(E*t){return t->cg.size();}
void copycg(E*t,P*out){copy(t->cg.begin(),t->cg.end(),out);}
}
'''
tmp=TemporaryDirectory();w=Path(tmp.name)
(w/"e.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(w/"e.cpp"),"-o",str(w/"e.so")],check=True)
d=C.CDLL(str(w/"e.so"));ptr=C.c_void_p
for name,args,ret in [("make",[ptr,C.c_int,C.c_uint64,ptr,ptr],ptr),
                       ("drop",[ptr],None),("conj",[ptr,ptr,ptr,C.c_int],C.c_int),
                       ("stab",[ptr,ptr,ptr,C.c_int],C.c_uint64),("ng",[ptr],C.c_int),
                       ("copycg",[ptr,ptr],None)]:
    f=getattr(d,name);f.argtypes=args;f.restype=ret

def small_generating_set(K):
    lookup={a.tobytes() for a in K};got={I.tobytes()};v=[I];gg=[]
    for a in K:
        if a.tobytes() in got:continue
        gg.append(a)
        for t in v:
            for g in gg:
                t1=t[g];k=t1.tobytes()
                if k not in got:got.add(k);v.append(t1)
        if len(v)==len(K):break
    assert got==lookup
    return np.array(gg,dtype=np.uint16)

def orbits(gg):
    gg=[g.tolist() for g in gg];rem=set(range(276));out=[]
    while rem:
        a=min(rem);q=[a];rem.remove(a)
        for t in q:
            for g in gg:
                u=g[t]
                if u in rem:q.append(u);rem.remove(u)
        out.append(q)
    return out

ZQ=Q.astype(np.int32);np.fill_diagonal(ZQ,0)
known={1796256000,44352000,13063680,10200960,3849120,2903040,699840,349920,322560,241920,190080,58320,27648,9072,6000,1440}
# Include the expected L3(4) extension (order 241920) in the search targets.
known.discard(241920)
printed=set()
def examine(K, prime):
    hgs=small_generating_set(K);orb=orbits(hgs);m=len(orb)
    if m>20:return
    ind=np.zeros((276,m),dtype=np.int32)
    for i,oo in enumerate(orb):ind[oo,i]=1
    sizes=ind.sum(axis=0).astype(np.int32)
    # If S is a single orbit of a set stabilizer then diag((Seidel_S)^3)
    # must be constant on S. This only filters; it does not identify any H.
    T=np.empty((m,m,m),dtype=np.int32)
    for i,oo in enumerate(orb):
        V=ind*ZQ[oo[0],:,None]
        T[i]=V.T @ ZQ @ V
    survivors=0;checked=0
    for off in range(1,1<<m,4096):
        vals=np.arange(off,min(off+4096,1<<m),dtype=np.int32)
        B=((vals[:,None]>>np.arange(m))&1).astype(np.int32)
        npts=B@sizes;ok=(npts>=4)&(npts<=138)
        B=B[ok];npts=npts[ok]
        if not len(B):continue
        counts=np.einsum("bi,kiJ,bJ->bk",B,T,B,optimize=True)
        lo=np.where(B,counts,1000000000).min(axis=1)
        hi=np.where(B,counts,-1000000000).max(axis=1)
        for b,sz in zip(B[lo==hi],npts[lo==hi]):
            survivors+=1
            s=np.ascontiguousarray(ind@b,dtype=np.uint8)
            mask=base64.b64encode(np.packbits(s,bitorder="little").tobytes()).decode()
            if mask in checked_masks:continue
            checked_masks.add(mask);checked+=1
            base=np.r_[I[s!=0],I[s==0]].astype(np.uint16)
            e=d.make(GS.ctypes.data,len(GS),N,I.ctypes.data,base.ctypes.data)
            assert e
            n=d.stab(e,s.ctypes.data,hgs.ctypes.data,len(hgs))
            assert n%len(K)==0 and N%n==0
            if n>len(K) and n>=5000 and n not in known and n not in printed:
                gg=np.empty((d.ng(e),276),dtype=np.uint16)
                d.copycg(e,gg.ctypes.data)
                obs=orbits(gg)
                if any(set(oo)==set(np.flatnonzero(s)) for oo in obs):
                    printed.add(n)
                    print("NEW SEED |H|",n,"index",N//n,"size",sz,
                          "H orbits",sorted(map(len,obs)),"subset base64",mask,flush=True)
            d.drop(e)
            if time.monotonic()-start>235:return
    print("K",len(K),"orbit sizes",sorted(sizes.tolist()),"regular unions",survivors,
          "new stabilizer computations",checked,"elapsed",round(time.monotonic()-start,1),flush=True)

checked_masks=set()
for prime,g,cen in [
        (7,powp(word("cadabcdcbddbbbbaaadacdadbcadaa"),3),42),
        (11,word("dbaaaadabdaa"),22),
        (23,GS[0],23)]:
    if time.monotonic()-start>235:break
    base=np.array(sum(cyc(g),[]),dtype=np.uint16)
    e=d.make(GS.ctypes.data,len(GS),N,g.ctypes.data,base.ctypes.data)
    assert e
    mats=[]
    for j in range(1,prime):
        h=powp(g,j);out=np.empty((cen,276),dtype=np.uint16)
        n=d.conj(e,h.ctypes.data,out.ctypes.data,cen)
        assert n in (0,cen) and all(np.array_equal(a[g],h[a]) for a in out[:n])
        mats.extend(out[:n])
    d.drop(e)
    L=np.array(mats);assert len(L)=={7:252,11:110,23:253}[prime]
    # Enumerate subgroups of N_G(P)/P up to conjugacy, hence all the
    # corresponding local seeds without guessing group presentations.
    pid={a.tobytes():j for j,a in enumerate(L)}
    powerP=[powp(g,j) for j in range(prime)]
    label=[-1]*len(L);cos=[]
    for i,a in enumerate(L):
        if label[i]!=-1:continue
        row=[pid[a[t].tobytes()] for t in powerP]
        for j in row:label[j]=len(cos)
        cos.append(row)
    q=len(cos);re=[L[r[0]] for r in cos]
    tb=[[label[pid[a[b].tobytes()]] for b in re] for a in re]
    one=label[pid[I.tobytes()]]
    inv=[next(j for j in range(q) if tb[i][j]==one) for i in range(q)]
    def conjkey(S):
        return min(tuple(sorted(tb[tb[j][t]][inv[j]] for t in S)) for j in range(q))
    sub=[frozenset([one])];seen={conjkey(sub[0])}
    for S in sub:
        for i in range(q):
            if i in S:continue
            U=set(S);todo=list(S);gen=list(S)+[i]
            for t in todo:
                for j in gen:
                    v=tb[t][j]
                    if v not in U:U.add(v);todo.append(v)
            key=conjkey(U)
            if key not in seen:seen.add(key);sub.append(frozenset(U))
    print("prime",prime,"normalizer",len(L),"quotient subgroup orders",
          sorted(map(len,sub)),flush=True)
    for S in sorted(sub,key=len,reverse=True):
        if time.monotonic()-start>235:break
        if prime==7 and len(S)<3:continue
        if prime==11 and len(S)<2:continue
        sel=[i for i in range(len(L)) if label[i] in S]
        examine(L[sel],prime)
print("New stabilizer orders",sorted(printed,reverse=True),
      "distinct subsets tested",len(checked_masks),flush=True)
```
