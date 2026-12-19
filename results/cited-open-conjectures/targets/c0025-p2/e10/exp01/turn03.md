```python
from collections import Counter, deque
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
from random import Random
from shutil import which
from tempfile import TemporaryDirectory
import ctypes as C
import importlib.util
import subprocess
import time
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

start = time.monotonic()
N = 495766656000
print("Optional local tools:", {x: bool(which(x)) for x in
      ("c++", "gap", "sage", "dreadnaut", "bliss", "Magma")}, flush=True)
print("Optional libraries:", {x: importlib.util.find_spec(x) is not None for x in
      ("libgap", "pynauty", "igraph", "mmgroup", "sage")}, flush=True)

I = np.arange(276, dtype=np.uint16)
poly = sum(1 << i for i in (0,1,5,6,7,9,11))
code = [0]
for j in range(12):
    code += [x ^ (poly << j) for x in code]
blocks = sorted(x for x in code if x.bit_count() == 7)
bid = {v: 23+i for i,v in enumerate(blocks)}
P = np.array([[1-2*((v>>i)&1) for i in range(23)] for v in blocks], dtype=np.int16)
Q = np.ones((276,276), dtype=np.int16)
Q[:23,23:], Q[23:,:23], Q[23:,23:] = P.T, P, (P@P.T-3)//4
np.fill_diagonal(Q,5)
assert np.array_equal(Q@Q,60*Q)

def bits(v):
    while v:
        t = v & -v
        yield t.bit_length()-1
        v ^= t

def extend(p):
    return p+[bid[sum(1<<p[j] for j in bits(v))] for v in blocks]

def adj(a):
    return [int.from_bytes(r.tobytes(),"little") for r in
            np.packbits(a,axis=1,bitorder="little")]

def iso(A,B,cells):
    def split(c,a,s):
        d = {}
        for v in bits(c):
            z = (a[v]&s).bit_count()
            d[z] = d.get(z,0)|(1<<v)
        return d
    def search(cells,q):
        while q:
            u,v=q.popleft()
            new=[]
            for x,y in cells:
                if x.bit_count()==1:
                    new.append((x,y)); continue
                a,b=split(x,A,u),split(y,B,v)
                if a.keys()!=b.keys() or any(a[k].bit_count()!=b[k].bit_count() for k in a):
                    return
                parts=[(a[k],b[k]) for k in sorted(a)]
                new.extend(parts)
                if len(parts)>1:
                    large=max(parts,key=lambda t:t[0].bit_count())
                    q.extend(t for t in parts if t!=large)
            cells=new
        choice=min(((x.bit_count(),k) for k,(x,y) in enumerate(cells)
                    if x.bit_count()>1),default=None)
        if choice is None:
            p=[0]*len(A)
            for x,y in cells:p[x.bit_length()-1]=y.bit_length()-1
            if all(sum(1<<p[j] for j in bits(a))==B[p[i]] for i,a in enumerate(A)):
                return p
            return
        k=choice[1];x,y=cells[k];u=x&-x
        for j in bits(y):
            v=1<<j
            p=search(cells[:k]+[(u,v),(x^u,y^v)]+cells[k+1:],deque([(u,v)]))
            if p is not None:return p
    return search(cells,deque(cells))

def force(cells,pairs):
    for i,j in pairs:
        u,v=1<<i,1<<j
        k=next(k for k,(x,y) in enumerate(cells) if x&u and y&v)
        x,y=cells[k]
        cells=cells[:k]+[(u,v)]+([(x^u,y^v)] if x!=u else [])+cells[k+1:]
    return cells

allp=(1<<276)-1; first=(1<<23)-1
inc=np.zeros_like(Q,dtype=bool);inc[:23,23:]=P.T<0;inc[23:,:23]=P<0
A=adj(inc)
hgs=[extend([(i+1)%23 for i in range(23)]),extend([2*i%23 for i in range(23)])]
for j in range(3,23):
    p=iso(A,A,force([(first,first),(allp^first,allp^first)],[(0,0),(1,1),(2,j)]))
    assert p is not None and np.array_equal(Q[np.ix_(p,p)],Q)
    hgs.append(p)
    if PermutationGroup([Permutation(g[:23]) for g in hgs]).order()==10200960:break

def desc(i):
    idx=[j for j in range(276) if j!=i];s=np.sign(Q[i])
    return idx,adj((s[:,None]*Q*s[None,:])[np.ix_(idx,idx)]<0)
_,A=desc(0);dst,B=desc(23);f=(1<<275)-1
q=iso(A,B,[(f,f)])
p=[23]+[dst[j] for j in q]
gs=np.ascontiguousarray(hgs+[p],dtype=np.uint16)
assert PermutationGroup([Permutation(g.tolist()) for g in gs]).order()==N

# These short restrictions survive a fresh sandbox. In the last generator
# signs on the basis are Q[p[0],p[j]] in sign, since Q[0,j]>0 there.
# The images of all other lines are uniquely recovered by inner products.
print("GENERATOR RESTRICTIONS, zero-based; last is signed:",
      gs[:,:23].tolist(), flush=True)
def extend_signed(b):
    b=np.array(b)
    s=np.sign(Q[b[0],b]);keys={}
    for j in range(276):
        v=s*Q[b,j]
        keys[tuple(v*np.sign(v[0]))]=j
    assert len(keys)==276
    return [keys[tuple(v*np.sign(v[0]))] for v in Q[:23].T]
assert np.array_equal(extend_signed(p[:23]),p)
print("Verified recoverable model in",round(time.monotonic()-start,1),"seconds",flush=True)

cpp=r'''
#include <array>
#include <vector>
#include <numeric>
#include <algorithm>
#include <random>
#include <cstdint>
#include <stdexcept>
using namespace std;
const int n=276;
using P=array<uint16_t,n>; using U=uint64_t;
P id(){P p;iota(p.begin(),p.end(),0);return p;}
P mul(const P&a,const P&b){P p;for(int j=0;j<n;j++)p[j]=a[b[j]];return p;}
P inv(const P&a){P p;for(int j=0;j<n;j++)p[a[j]]=j;return p;}
struct DS{array<int,n>a;DS(){iota(a.begin(),a.end(),0);}
 int root(int i){return a[i]==i?i:a[i]=root(a[i]);}
 void join(int i,int j){i=root(i);j=root(j);if(i!=j)a[j]=i;}};
struct L{int b,from=-1,ex=0;array<int,n>pos,orb;vector<P>t,ti;
 vector<array<int,3>> ck;
 L(int x):b(x){pos.fill(-1);pos[b]=0;t.push_back(id());ti.push_back(id());}};
struct E{
 vector<L>ls;P g,h,ans,gp[5],hp[5];array<int,n>gl,hl;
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
  if(prod!=size)throw runtime_error("order");
  for(auto &l:tmp)if(l.t.size()>1)ls.push_back(move(l));
  gl=lens(g);gp[0]=id();for(int e=1;e<=4;e++)gp[e]=mul(g,gp[e-1]);
  DS d;for(int i=int(ls.size())-1;i>=0;i--){auto &l=ls[i];
   for(const auto&t:l.t)for(int j=0;j<n;j++)d.join(j,t[j]);
   array<int,n>sz{};for(int j=0;j<n;j++){l.orb[j]=d.root(j);sz[l.orb[j]]++;}
   for(int j=0;j<n;j++)if(sz[l.orb[j]]==1)for(int e=1;e<=min(4,gl[j]);e++){
    int w=gp[e][j];l.ck.push_back({j,e,l.orb[w]});if(w==l.b){l.from=j;l.ex=e;}}
   stable_sort(l.ck.begin(),l.ck.end(),[&](const auto&a,const auto&b){
    return sz[a[2]]<sz[b[2]];});}}
 void seth(const P&v){h=v;hl=lens(h);hp[0]=id();for(int e=1;e<=4;e++)hp[e]=mul(h,hp[e-1]);}
 bool dfs(int i,const P&p,const P&pi){
  if(i==int(ls.size())){for(int j=0;j<n;j++)if(p[g[j]]!=h[p[j]])return false;
   ans=p;return true;}
  auto &l=ls[i];for(const auto&a:l.ck)
   if(l.orb[pi[hp[a[1]][p[a[0]]]]]!=a[2])return false;
  int b=0,z=l.t.size();if(l.from>=0){b=l.pos[pi[hp[l.ex][p[l.from]]]];
   if(b<0)return false;z=b+1;}
  for(int k=b;k<z;k++){if(hl[p[l.t[k][l.b]]]!=gl[l.b])continue;
   if(k==0){if(dfs(i+1,p,pi))return true;}
   else if(dfs(i+1,mul(p,l.t[k]),mul(l.ti[k],pi)))return true;}
  return false;}
 U cent(){seth(g);vector<P>cg;U c=1;
  for(int i=int(ls.size())-1;i>=0;i--){auto &l=ls[i];DS d;
   auto add=[&](const P&a){for(int j=0;j<n;j++)d.join(j,a[j]);};
   for(const auto&a:cg)add(a);vector<int>no;
   for(int k=1;k<int(l.t.size());k++){const P&t=l.t[k];int v=t[l.b];
    if(gl[v]!=gl[l.b]||d.root(v)==d.root(l.b))continue;
    bool skip=false;for(int w:no)if(d.root(w)==d.root(v)){skip=true;break;}
    if(skip)continue;
    if(dfs(i+1,t,l.ti[k])){cg.push_back(ans);add(ans);}else no.push_back(v);}
   int m=0;for(int j=0;j<n;j++)if(d.root(j)==d.root(l.b))m++;c*=m;}
  return c;}
};
extern "C"{
void* make(const P*gs,int k,U sz,const P*x,const P*b){
 try{return new E(gs,k,sz,*x,*b);}catch(const runtime_error&){return nullptr;}}
void drop(E*t){delete t;}
int same(E*t,const P*h){t->seth(*h);return t->dfs(0,id(),id());}
U cent(E*t){return t->cent();}
}
'''
def cycles(a):
    p=a.tolist();seen=bytearray(276);out=[]
    for j in range(276):
        if not seen[j]:
            y=[];i=j
            while not seen[i]:y.append(i);seen[i]=1;i=p[i]
            out.append(y)
    return sorted(out,key=lambda y:(-len(y),y[0]))

def power(a,k):
    b=I
    while k:
        if k&1:b=b[a]
        a=a[a];k//=2
    return b

def candidate_buckets():
    rng=Random(31688)
    by={}
    for _ in range(3600):
        word=''.join(chr(97+rng.randrange(len(gs))) for _ in range(rng.randrange(5,32)))
        a=I
        for ch in word:a=a[gs[ord(ch)-97]]
        lens=tuple(map(len,cycles(a)));o=lcm(*lens)
        for k in range(1,o+1):
            if o%k:continue
            sh=tuple(sorted((v//gcd(v,k) for v in lens for _ in range(gcd(v,k))),reverse=True))
            if len(by.get(sh,[]))>=8:continue
            b=power(a,k)
            if not any(np.array_equal(z,b) for z,_,_ in by.get(sh,[])):
                by.setdefault(sh,[]).append((b,word,k))
    return by

if which("c++"):
    with TemporaryDirectory() as td:
        w=Path(td)
        (w/"engine.cpp").write_text(cpp)
        subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(w/"engine.cpp"),
                        "-o",str(w/"engine.so")],check=True)
        dll=C.CDLL(str(w/"engine.so"));ptr=C.c_void_p
        dll.make.argtypes=[ptr,C.c_int,C.c_uint64,ptr,ptr];dll.make.restype=ptr
        dll.drop.argtypes=[ptr];dll.drop.restype=None
        dll.cent.argtypes=[ptr];dll.cent.restype=C.c_uint64
        dll.same.argtypes=[ptr,ptr];dll.same.restype=C.c_int
        by=candidate_buckets()
        print("Observed distinct cycle shapes:",len(by),flush=True)
        total=D=0; cl=0
        for sh,els in sorted(by.items(),key=lambda z:(-lcm(*z[0]),z[0])):
            engines=[]
            o=lcm(*sh)
            test=els.copy()
            a,word,k=els[0]
            for j in range(2,o):
                if gcd(j,o)==1:test.append((power(a,j),word,k*j))
            for a,word,k in test:
                if any(dll.same(e,a.ctypes.data) for e in engines):continue
                if o==1:c=N
                else:
                    b=np.array(sum(cycles(a),[]),dtype=np.uint16)
                    e=dll.make(gs.ctypes.data,len(gs),N,a.ctypes.data,b.ctypes.data)
                    assert e,"incomplete stabilizer chain"
                    c=dll.cent(e);engines.append(e)
                assert c and N%c==0 and c%o==0
                cl+=1;total+=N//c
                if sh.count(1)==0:D+=N//c
                print("CLASS",cl,"ord",o,"cent",c,"fix",sh.count(1),
                      "word",word,k,"seconds",round(time.monotonic()-start,1),flush=True)
            for e in engines:dll.drop(e)
        print("Represented",cl,"classes and",total,"elements; missing",N-total,
              "natural action derangement mass accounted for",Fraction(D,N),flush=True)
```
