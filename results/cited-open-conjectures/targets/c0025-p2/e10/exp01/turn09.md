```python
from collections import Counter, defaultdict, deque
from itertools import chain
from math import gcd, lcm
from pathlib import Path
from random import Random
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
def power(a,k):
    b=I
    while k:
        if k&1:b=b[a]
        a=a[a];k//=2
    return b
def inverse(a):return np.argsort(a).astype(np.uint16)
def cycles(a):
    p=a.tolist();seen=bytearray(276);out=[]
    for i in range(276):
        if not seen[i]:
            row=[];j=i
            while not seen[j]:row.append(j);seen[j]=1;j=p[j]
            out.append(row)
    return sorted(out,key=lambda r:(-len(r),r[0]))
def order(a):return lcm(*(len(r) for r in cycles(a)))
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
Z=[];R=[];gbuckets=defaultdict(list)
for row in rows.strip().splitlines():
    z,w,k=row.split()
    a=power(word(w),int(k));gbuckets[tuple(map(len,cycles(a)))].append(len(R))
    R.append(a);Z.append(int(z))
assert sum(N//z for z in Z)==N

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
    def __init__(self,gg,n,g):
        gg=np.ascontiguousarray(gg,dtype=np.uint16);g=np.ascontiguousarray(g)
        b=np.array(list(chain.from_iterable(cycles(g))),dtype=np.uint16)
        self.e=d.make(gg.ctypes.data,len(gg),n,g.ctypes.data,b.ctypes.data)
        assert self.e,"incomplete transversal chain"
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

parent_eng={}
def parent(a,sh):
    ids=gbuckets[sh]
    if len(ids)==1:return ids[0]
    for j in ids:
        if j not in parent_eng:parent_eng[j]=Engine(GS,N,R[j])
        if parent_eng[j].trans(a) is not None:return j
    raise AssertionError("parent fusion failed")

def randoms(gg):
    rng=Random(89283);pool=list(gg)*3;p=I
    for trial in range(10000000):
        i,j=rng.sample(range(len(pool)),2)
        pool[i]=pool[i][pool[j]];p=p[pool[i]]
        if trial>=100:yield p

def orbit_labels(gg):
    gg=[a.tolist() for a in gg];orb=[-1]*276
    for i in range(276):
        if orb[i]>=0:continue
        queue=[i];orb[i]=i
        for v in queue:
            for a in gg:
                if orb[a[v]]<0:orb[a[v]]=i;queue.append(a[v])
    return orb

def classes(gg,n):
    if n==1:return [(I,1)]
    orb=orbit_labels(gg)
    seen=defaultdict(list);out=[];total=0
    def add(a):
        nonlocal total
        cy=cycles(a);sh=tuple(map(len,cy))
        key=tuple(sorted((orb[row[0]],len(row)) for row in cy))
        if any(e.trans(a) is not None for e in seen[key]):return
        e=Engine(gg,n,a)
        c=n if len(cy)==276 else d.cent(e.e)
        assert n%c==0 and c%lcm(*sh)==0
        seen[key].append(e);out.append((a,n//c));total+=n//c
        assert total<=n
    add(I)
    for a in chain(gg,randoms(gg)):
        if total==n:break
        o=order(a)
        for k in range(1,o):
            if k==1 or o%k==0 or gcd(k,o)==1:add(power(a,k))
            if total==n:break
        if time.monotonic()-start>267:
            raise TimeoutError(("class equation incomplete",total,n))
    assert sum(c for a,c in out)==n
    return out

def enlarge(E,x,p):
    return np.concatenate([E[:,power(x,j)] for j in range(p)])
def fingerprint(E):
    f=(E==I)
    return (len(E),tuple(sorted(Counter(f.sum(axis=1).tolist()).items())),
            tuple(sorted(Counter(f.sum(axis=0).tolist()).items())))

class Local:
    def __init__(self,E,p):
        self.E=E
        fix=(E==I).sum(axis=1).tolist();cnt=Counter(fix)
        span=I[None,:];ins={I.tobytes()};self.basis=[];self.eng=[]
        c=N;gg=GS
        for i in sorted(range(1,len(E)),key=lambda i:(cnt[fix[i]],fix[i],i)):
            x=E[i]
            if x.tobytes() in ins:continue
            self.basis.append(i)
            e=Engine(gg,c,x);self.eng.append(e);c,gg=e.central()
            span=enlarge(span,x,p);ins.update(a.tobytes() for a in span)
            if len(span)==len(E):break
        assert len(span)==len(E)
        self.c=c;self.cg=gg;self.fix=fix
    def targets(self,F):
        fs=(F==I).sum(axis=1).tolist()
        return [[j for j,f in enumerate(fs) if f==self.fix[i]] for i in self.basis]
    def transport(self,F,tg,k,t):
        if k==len(self.basis):return t
        ti=inverse(t)
        for j in tg[k]:
            u=self.eng[k].trans(ti[F[j][t]])
            if u is not None:
                v=self.transport(F,tg,k+1,t[u])
                if v is not None:return v
    def same(self,F):
        t=self.transport(F,self.targets(F),0,I)
        if t is None:return False
        ti=inverse(t)
        assert {t[a[ti]].tobytes() for a in self.E}=={a.tobytes() for a in F}
        return True
    def norm(self):
        E=self.E;ix={a.tobytes():j for j,a in enumerate(E)}
        gg=list(self.cg);n=self.c;tg=self.targets(E)
        for k in reversed(range(len(self.basis))):
            x=self.basis[k];pa=list(range(len(E)))
            def root(i):
                while pa[i]!=i:pa[i]=pa[pa[i]];i=pa[i]
                return i
            def use(t):
                ti=inverse(t)
                for i,a in enumerate(E):
                    j=ix[t[a[ti]].tobytes()];pa[root(i)]=root(j)
            for t in gg:use(t)
            no=[]
            for j in tg[k]:
                if root(x)==root(j) or any(root(v)==root(j) for v in no):continue
                u=self.eng[k].trans(E[j])
                t=None if u is None else self.transport(E,tg,k+1,u)
                if t is None:no.append(j)
                else:gg.append(t);use(t)
            n*=sum(root(i)==root(x) for i in range(len(E)))
        assert N%n==0
        return gg,n

# Every elementary abelian extension of E has a new order-p generator
# in C_G(E). Taking all C_G(E)-classes suffices since C_G(E) fixes E.
# For small C/E take all cosets instead; no random search is used to
# declare that there are no more extension classes.
def extensions(L,p):
    E=L.E;c=L.c
    if c%(p*len(E)):return
    if c<=25000:
        lookup={a.tobytes() for a in E}
        cos=[I]
        for a in cos:
            for b in L.cg:
                z=a[b]
                if z.tobytes() not in lookup:
                    lookup.update(v.tobytes() for v in E[:,z])
                    cos.append(z)
        assert len(lookup)==c and len(cos)*len(E)==c
        pool=cos[1:]
    else:
        pool=[a for a,s in classes(L.cg,c)]
    seen={a.tobytes() for a in E}
    for a in pool:
        if a.tobytes() in seen or not np.array_equal(power(a,p),I):continue
        F=enlarge(E,a,p)
        assert len({v.tobytes() for v in F})==len(F)
        seen.update(v.tobytes() for v in F)
        yield F

for p in (2,3,5,7,11,23):
    todo=deque(enlarge(I[None,:],a,p) for a in R if order(a)==p)
    known=defaultdict(list);summary=[];minimum=N+1
    while todo:
        E=todo.popleft();key=fingerprint(E)
        if any(L.same(E) for L in known[key]):continue
        L=Local(E,p);known[key].append(L)
        gg,n=L.norm()
        cl=classes(gg,n)
        hits=[0]*42
        for a,m in cl:hits[parent(a,tuple(map(len,cycles(a))))]+=m
        assert sum(hits)==n and all(z*m%n==0 for z,m in zip(Z,hits))
        omit=[i for i,m in enumerate(hits) if not m]
        D=sum(N//Z[i] for i in omit)
        minimum=min(minimum,D)
        summary.append((len(E),L.c,n,len(cl),D))
        if len(known[key])>1:
            print("FINGERPRINT COLLISION RESOLVED",p,len(E),L.c,n,flush=True)
        if n>=20000 or p>=5 or n in (1440,9072):
            print("LOCAL",p,len(E),"centralizer",L.c,"normalizer",n,"k(H)",len(cl),
                  "D",D,"delta",Fraction(D,N),"omitted",[j+1 for j in omit],flush=True)
        # Compare candidates as they are generated. Exact witnesses, not
        # fingerprints, justify merging two elementary abelian subgroups.
        children={}
        for F in extensions(L,p):
            tag=tuple(sorted(a.tobytes() for a in F))
            if tag not in children:
                children[tag]=True
                todo.append(F)
        if time.monotonic()-start>258:
            raise TimeoutError(("unfinished prime",p,len(todo)))
    print("EXHAUSTED prime",p,"count by elementary abelian order",
          sorted(Counter(x[0] for x in summary).items()),"normalizer orders",
          sorted(Counter(x[2] for x in summary).items()),"minimum delta",
          Fraction(minimum,N),"elapsed",round(time.monotonic()-start,1),flush=True)
```
