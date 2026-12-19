```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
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
def cycles(a):
    p=a.tolist();seen=bytearray(276);out=[]
    for i in range(276):
        if not seen[i]:
            row=[];j=i
            while not seen[j]:row.append(j);seen[j]=1;j=p[j]
            out.append(row)
    return sorted(out,key=lambda r:(-len(r),r[0]))
def shape(a):return tuple(map(len,cycles(a)))
def inverse(a):return np.argsort(a).astype(np.uint16)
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
    a=power(word(w),int(k));buckets[shape(a)].append(len(R));R.append(a);Z.append(int(z))
assert sum(N//z for z in Z)==N

def result(label,fix):
    assert all(f>=0 for f in fix) and sum(N//z*f for f,z in zip(fix,Z))==N
    omit=[i+1 for i,f in enumerate(fix) if not f]
    D=sum(N//Z[i-1] for i in omit)
    print("RESULT",label,"index",fix[-1],"omitted",omit,"D",D,
          "delta",Fraction(D,N),"gap",325*D-89*N,flush=True)

# The triple sign is invariant under switching signs of the equiangular
# lines. The two suborbits of a point-pair have distinct sizes 112 and 162.
from itertools import combinations
def triplefix(a):
    cy=cycles(a);one=[c[0] for c in cy if len(c)==1];counts=[0,0]
    def inc(i,j,k):
        counts[int(Q[i,j]*Q[j,k]*Q[k,i]>0)]+=1
    for c in cy:
        if len(c)==3:inc(*c)
        if len(c)==2:
            for j in one:inc(*c,j)
    # Vectorize the triples of fixed points, including the identity case.
    for i,x in enumerate(one):
        for j in range(i+1,len(one)-1):
            y=one[j];z=one[j+1:]
            plus=np.count_nonzero(Q[x,y]*Q[y,z]*Q[z,x]>0)
            counts[1]+=int(plus);counts[0]+=len(z)-int(plus)
    return counts
tf=list(map(triplefix,R))
for s in (0,1):
    fix=[f[s] for f in tf]
    assert fix[-1] in (1416800,2049300)
    result("triple sign "+str(2*s-1),fix)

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
def parent(a,sh):
    ids=buckets[sh]
    if len(ids)==1:return ids[0]
    for j in ids:
        if j not in ge:ge[j]=Engine(GS,N,R[j])
        if ge[j].trans(a) is not None:return j
    raise AssertionError("no parent class")
def randoms(gg,seed):
    rng=Random(seed);pool=list(gg)*3;v=I
    for j in range(10000000):
        a,b=rng.sample(range(len(pool)),2)
        pool[a]=pool[a][pool[b]];v=v[pool[a]]
        if j>=100:yield v
def analyze(label,hs,n,extra=()):
    orb=[-1]*276;hg=[a.tolist() for a in hs]
    for i in range(276):
        if orb[i]>=0:continue
        queue=[i];orb[i]=i
        for v in queue:
            for a in hg:
                if orb[a[v]]<0:orb[a[v]]=i;queue.append(a[v])
    seen=defaultdict(list);mass=[0]*42;total=0;nr=0
    def add(a):
        nonlocal total,nr
        cy=cycles(a);sh=tuple(map(len,cy))
        key=tuple(sorted((orb[row[0]],len(row)) for row in cy))
        if any(e.trans(a) is not None for e in seen[key]):return
        e=Engine(hs,n,a)
        c=n if len(cy)==276 else d.cent(e.e)
        assert n%c==0 and c%lcm(*sh)==0
        j=parent(a,sh);assert Z[j]%c==0
        seen[key].append(e);total+=n//c;mass[j]+=n//c;nr+=1
        assert total<=n
    add(I)
    for a in [*extra,*hs]:
        o=lcm(*shape(a))
        for k in range(1,o):add(power(a,k))
    deadline=time.monotonic()+7
    for a in randoms(hs,48419):
        if total==n or time.monotonic()>deadline:break
        o=lcm(*shape(a))
        for k in range(1,o):
            if k==1 or o%k==0 or gcd(k,o)==1:add(power(a,k))
            if total==n:break
    print("H class count",nr,"sum",total,"of",n,flush=True)
    if n==total:
        assert all(z*m%n==0 for z,m in zip(Z,mass))
        result(label,[z*m//n for z,m in zip(Z,mass)])

def enlarge(E,x,p):
    return np.concatenate([E[:,power(x,j)] for j in range(p)])
def norm(E,p):
    # Pointwise centralizers of an ordered basis. To transport the basis
    # onto a basis in E, choose images successively modulo these centralizers.
    ix={a.tobytes():j for j,a in enumerate(E)}
    assert len(ix)==len(E)
    fix=(E==I).sum(axis=1).tolist();cnt=Counter(fix)
    span=I[None,:];ins={I.tobytes()};basis=[];eng=[];tg=[]
    size=N;gs=GS
    for i in sorted(range(1,len(E)),key=lambda i:(cnt[fix[i]],fix[i],i)):
        x=E[i]
        if x.tobytes() in ins:continue
        basis.append(i);tg.append([j for j,f in enumerate(fix) if f==fix[i]])
        e=Engine(gs,size,x);eng.append(e);size,gs=e.central()
        span=enlarge(span,x,p);ins.update(a.tobytes() for a in span)
        if len(span)==len(E):break
    assert len(span)==len(E)
    central_gens=list(gs);central_order=size;gs=list(gs)
    def complete(k,t):
        if k==len(basis):return t
        ti=inverse(t)
        for j in tg[k]:
            c=eng[k].trans(ti[E[j][t]])
            if c is not None:
                v=complete(k+1,t[c])
                if v is not None:return v
    for k in reversed(range(len(basis))):
        x=basis[k];pa=list(range(len(E)))
        def root(i):
            while pa[i]!=i:pa[i]=pa[pa[i]];i=pa[i]
            return i
        def use(t):
            ti=inverse(t)
            for i,a in enumerate(E):
                j=ix[t[a[ti]].tobytes()];pa[root(i)]=root(j)
        for t in gs:use(t)
        no=[]
        for j in tg[k]:
            if root(x)==root(j) or any(root(v)==root(j) for v in no):continue
            u=eng[k].trans(E[j])
            t=None if u is None else complete(k+1,u)
            if t is None:no.append(j)
            else:gs.append(t);use(t)
        size*=sum(root(i)==root(x) for i in range(len(E)))
    assert N%size==0
    return gs,size,central_gens,central_order,[E[i] for i in basis]

known_orders={2903040,190080,699840,9072,58320,6000,1200,252,110,253}
done=set(known_orders)
for p,ids,maxrank in [(3,[37,38,39],5),(2,[40,41],5),(5,[33,34],3)]:
    todo=deque(enlarge(I[None,:],R[i-1],p) for i in ids);seen=set()
    queued=set()
    def fingerprint(E):
        f=(E==I)
        return (len(E),tuple(sorted(Counter(f.sum(axis=1).tolist()).items())),
                tuple(sorted(Counter(f.sum(axis=0).tolist()).items())))
    while todo and time.monotonic()-start<225:
        E=todo.popleft();key=fingerprint(E)
        if key in seen:continue
        seen.add(key)
        hs,n,cg,c,basis=norm(E,p)
        print("LOCAL",p,"E order",len(E),"element fix profile",key[1],
              "centralizer",c,"normalizer",n,"index",N//n,flush=True)
        if n>=1000 and n not in done:
            done.add(n)
            print("Encoding of E basis images of 0..22 (base64 little-endian uint16):",
                  base64.b64encode(np.array([a[:23] for a in basis],dtype="<u2").tobytes()).decode(),
                  flush=True)
            analyze("E"+str(len(E))+" normalizer order "+str(n),hs,n,basis)
        if len(E)>=p**maxrank or c%(p*len(E)):continue
        current={a.tobytes() for a in E}
        cand=list(cg)
        r=randoms(cg,7410+len(E))
        cand.extend(next(r) for _ in range(450))
        for a in cand:
            o=lcm(*shape(a))
            if o%p:continue
            x=power(a,o//p)
            if x.tobytes() in current:continue
            child=enlarge(E,x,p)
            fp=fingerprint(child)
            if fp not in queued:
                todo.append(child);queued.add(fp)
    print("Distinct local fingerprints processed for",p,":",len(seen),
          "queued but unprocessed",len(todo),"elapsed",round(time.monotonic()-start,1),flush=True)
```
