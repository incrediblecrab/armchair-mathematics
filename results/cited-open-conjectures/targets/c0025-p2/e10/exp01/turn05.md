```python
from collections import defaultdict, Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import ctypes as C
import subprocess, time
import numpy as np

start = time.monotonic()
N = 495766656000
I = np.arange(276, dtype=np.uint16)
code = [0]
for j in range(12):
    code += [x ^ (0xae3 << j) for x in code]
blocks = sorted(x for x in code if x.bit_count() == 7)
assert len(blocks) == 253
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
def power(a,k):
    b=I
    while k:
        if k&1:b=b[a]
        a=a[a];k//=2
    return b
def cycles(a):
    p=a.tolist();seen=bytearray(276);out=[]
    for i in range(276):
        if not seen[i]:
            row=[];j=i
            while not seen[j]:row.append(j);seen[j]=1;j=p[j]
            out.append(row)
    return sorted(out,key=lambda r:(-len(r),r[0]))
def shape(cy):
    return tuple(map(len,cy))

rows = """
30 bdcadbbbaccddcaadcbadadd 1
24 cabdacbacadabbabdaa 1
24 acdbaccabdbcbcccbbcadbdabadbda 1
23 bccdababcabbbabadccaa 1
23 bacadda 1
22 ccbbccbcdc 1
22 abcdcdabadccdaabccbdcabaaaaca 1
21 cadabcdcbddbbbbaaadacdadbcadaa 1
20 dbadddcdabbaaabbbacca 1
20 cccdaaac 1
18 abcada 1
15 ccddbdbbbcabbc 1
30 ccbabddbdacbbbbdccdaad 1
14 adbdbbadcbacaadcbbadbbbbbbdda 1
36 bcddbbcbbbdcacaba 1
144 cabbbdcadcdaaacbbccaad 1
48 acdbaccabdbcbcccbbcadbdabadbda 2
22 dbaaaadabdaa 1
22 ddcdbdabbabdcccbccddccaa 1
60 dbadddcdabbaaabbbacca 2
20 daddcaaddddbdbdaba 1
81 ccbcbaaaacbaccddcdcdccaabaadcab 1
162 abcada 2
192 cabdacbacadabbabdaa 3
192 acdbaccabdbcbcccbbcadbdabadbda 3
32 cdcbdbadd 1
42 cadabcdcbddbbbbaaadacdadbcadaa 3
216 bcddbbcbbbdcacaba 2
1296 abcada 3
4320 acdbaccabdbcbcccbbcadbdabadbda 4
108 acbaddbdacdcadbcccbaccddda 1
72 cbadbacbbbbcbacbabcb 1
300 ccddbdbbbcabbc 3
1500 ccbabddbdacbbbbdccdaad 3
23040 dbadddcdabbaaabbbacca 5
1536 acdbaccabdbcbcccbbcadbdabadbda 6
29160 ccddbdbbbcabbc 5
349920 acdbaccabdbcbcccbbcadbdabadbda 8
4536 cadabcdcbddbbbbaaadacdadbcadaa 7
2903040 acdbaccabdbcbcccbbcadbdabadbda 12
190080 daddcaaddddbdbdaba 5
495766656000 a 23
"""
R=[];Z=[];buckets=defaultdict(list)
for row in rows.strip().splitlines():
    z,w,k=row.split()
    a=power(word(w),int(k)); buckets[shape(cycles(a))].append(len(R))
    R.append(a);Z.append(int(z))
assert len(R)==42 and sum(N//z for z in Z)==N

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
struct L{int b,from=-1,ex=0;array<int,n>pos,orb;vector<P>t,ti;vector<array<int,3>> ck;
 L(int x):b(x){pos.fill(-1);pos[b]=0;t.push_back(id());ti.push_back(id());}};
struct E{
 vector<L>ls;vector<P>cg;P g,h,ans,gp[5],hp[5];array<int,n>gl,hl;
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
 U cent(){seth(g);cg.clear();U c=1;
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
 try{return new E(gs,k,sz,*x,*b);}catch(int){return nullptr;}}
void drop(E*t){delete t;}
int same(E*t,const P*h,P*out){t->seth(*h);if(!t->dfs(0,id(),id()))return 0;
 *out=t->ans;return 1;}
U cent(E*t){return t->cent();}
int cnt(E*t){return t->cg.size();}
void copycg(E*t,P*out){copy(t->cg.begin(),t->cg.end(),out);}
}
'''
tmp=TemporaryDirectory();w=Path(tmp.name)
(w/"e.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(w/"e.cpp"),"-o",str(w/"e.so")],check=True)
d=C.CDLL(str(w/"e.so"));ptr=C.c_void_p
for name,args,ret in [("make",[ptr,C.c_int,C.c_uint64,ptr,ptr],ptr),
                       ("drop",[ptr],None),("same",[ptr,ptr,ptr],C.c_int),
                       ("cent",[ptr],C.c_uint64),("cnt",[ptr],C.c_int),("copycg",[ptr,ptr],None)]:
    f=getattr(d,name);f.argtypes=args;f.restype=ret
class Engine:
    def __init__(self,gs,n,g):
        gs=np.ascontiguousarray(gs,dtype=np.uint16);g=np.ascontiguousarray(g)
        b=np.array(sum(cycles(g),[]),dtype=np.uint16)
        self.e=d.make(gs.ctypes.data,len(gs),n,g.ctypes.data,b.ctypes.data)
        assert self.e,"incomplete chain"
        self.g=g
    def __del__(self):
        if getattr(self,"e",None):d.drop(self.e)
    def trans(self,h):
        h=np.ascontiguousarray(h);v=np.empty_like(I)
        if d.same(self.e,h.ctypes.data,v.ctypes.data):
            assert np.array_equal(v[self.g],h[v])
            return v
    def central(self):
        c=d.cent(self.e);v=np.empty((d.cnt(self.e),276),dtype=np.uint16)
        d.copycg(self.e,v.ctypes.data)
        assert all(np.array_equal(a[self.g],self.g[a]) for a in v)
        return c,list(v)
ge={}
def parent_class(a,sh):
    ids=buckets[sh]
    if len(ids)==1:return ids[0]
    for j in ids:
        if j not in ge:ge[j]=Engine(GS,N,R[j])
        if ge[j].trans(a) is not None:return j
    raise AssertionError("no parent class")
def normalizer(j):
    a=R[j];o=lcm(*shape(cycles(a)));e=Engine(GS,N,a)
    c,gg=e.central();assert c==Z[j]
    ne=1
    for k in range(2,o):
        if gcd(o,k)==1:
            t=e.trans(power(a,k))
            if t is not None:gg.append(t);ne+=1
    return np.array(gg,dtype=np.uint16),c*ne

def analyze(label,hs,n,extra=(),seconds=10):
    t0=time.monotonic()
    # Record cycle lengths separately on each H-orbit; exact conjugacy
    # still decides every collision, both in H and when fusing into G.
    hg=[a.tolist() for a in hs];orb=[-1]*276
    for i in range(276):
        if orb[i]>=0:continue
        queue=[i];orb[i]=i
        for v in queue:
            for a in hg:
                if orb[a[v]]<0:orb[a[v]]=i;queue.append(a[v])
    seen=defaultdict(list);mass=[0]*42;total=0;nr=0
    def add(a):
        nonlocal total,nr
        cy=cycles(a);sh=shape(cy)
        key=tuple(sorted((orb[row[0]],len(row)) for row in cy))
        if any(e.trans(a) is not None for e in seen[key]):return
        e=Engine(hs,n,a)
        if len(cy)==276:c=n
        else:c=d.cent(e.e)
        assert n%c==0 and c%lcm(*sh)==0
        j=parent_class(a,sh);assert Z[j]%c==0
        seen[key].append(e);total+=n//c;mass[j]+=n//c;nr+=1
        assert total<=n
    add(I)
    for a in [*extra,*hs]:
        o=lcm(*shape(cycles(a)))
        for k in range(1,o):add(power(a,k))
    rng=Random(89283);pool=list(hs)*3;p=I
    trial=0
    while total<n and time.monotonic()-t0<seconds:
        i,j=rng.sample(range(len(pool)),2)
        pool[i]=pool[i][pool[j]];p=p[pool[i]];trial+=1
        if trial<100:continue
        o=lcm(*shape(cycles(p)))
        for k in range(1,o):
            if k==1 or o%k==0 or gcd(k,o)==1:add(power(p,k))
            if total==n:break
    print(label,"|H|",n,"index",N//n,"H-classes",nr,"H-class sum",total,
          "unaccounted",n-total,"seconds",round(time.monotonic()-t0,2),flush=True)
    if total<n:return
    omitted=[j+1 for j,m in enumerate(mass) if not m]
    fix=[divmod(z*m,n) for z,m in zip(Z,mass)]
    assert all(rem==0 for _,rem in fix) and sum((N//z)*f for z,(f,_) in zip(Z,fix))==N
    D=sum(N//Z[j-1] for j in omitted)
    print("OMITTED",omitted,"D",D,"delta",Fraction(D,N),"325D-89N",325*D-89*N,flush=True)

for j in [40,41,38,39,37,34,33,27,18,4]:
    hs,n=normalizer(j-1)
    analyze("N(<class %d>)"%j,hs,n,[R[j-1]],10)

# Stabilizers of the two kinds of triples. Orbit-stabilizer twice
# avoids enumerating millions of triples. The setwise stabilizer
# extends the pointwise one by the induced permutations of the triple.
from sympy.combinatorics import Permutation, PermutationGroup
G=PermutationGroup([Permutation(v.tolist()) for v in GS])
K=G.pointwise_stabilizer([0,1])
print("Two-point stabilizer suborbits:",[len(s) for s in K.orbits()],flush=True)
from itertools import permutations
def stabilize_set(triple):
    fixed=G.pointwise_stabilizer(list(triple))
    gg=[np.array(h.array_form,dtype=np.uint16) for h in fixed.generators]
    for target in permutations(triple):
        if tuple(triple)==target:continue
        a=G.identity;sub=G
        for v,u in zip(triple,target):
            prev=a(v)
            t=sub.orbit_rep(prev,u)
            if t is False:break
            a=a*t;sub=sub.stabilizer(u)
        else:
            assert tuple(a(v) for v in triple)==target
            gg.append(np.array(a.array_form,dtype=np.uint16))
    hs=np.array(gg)
    n=int(PermutationGroup([Permutation(a.tolist()) for a in hs]).order())
    return hs,n
for orbit in K.orbits():
    if len(orbit)>1:
        triple=[0,1,min(orbit)]
        hs,n=stabilize_set(triple)
        assert N//n==276*275*len(orbit)//6
        analyze("triple "+str(triple),hs,n,seconds=12)
```
