```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
from time import monotonic
import ctypes as ct, subprocess
from pysat.solvers import Solver

# Audit the final 17 without identifying a red initial order with its
# reflection. Also measure whether the earlier reflection test dropped
# any entire orbit. The second sweep uses the required terminal wire
# permutation, not just the crossing counters, as its acceptance test.
def pts(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(xs): return sum(1<<i for i in xs)
def full(G,A):
    G=list(G); A=list(A)
    G.extend(1<<i for i in pts(511^sum(G)))
    for i,j in C(range(9),2):
        x=(1<<i)|(1<<j)
        if all(x&h!=x for h in G+A): A.append(x)
    return tuple(sorted(G)),tuple(sorted(A))
D={i:full(*x) for i,x in {
  5161:((66,129),(11,21,38,504)),5164:((504,),(11,21,38)),
  9037:((10,36,65),(13,22,504)),9038:((36,66,129),(13,22,504)),
  9039:((504,),(13,22)),9040:((3,504),(13,22)),
  13300:((18,33),(15,504)),13301:((20,34,65),(15,504)),13302:((504,),(15,)),
  13975:((496,),(19,37,73,142)),41164:((20,34,65),(271,496)),41165:((24,36,66,129),(271,496))}.items()}
pairs=[(13975,41165),(9040,13302),(13302,9037),(13302,9038),(13302,13302),
       (9040,5161),(9040,9037),(9040,9038),(9040,9040),(9040,13300),
       (9040,13301),(9040,41164),(5164,9037),(5164,9038),(5164,13301),
       (5164,41164),(9039,13301)]

@lru_cache(None)
def aut(S):
    G,A=S; cells=defaultdict(list)
    for i in range(sum(g.bit_count() for g in G)):
        cells[next(g.bit_count() for g in G if g>>i&1),
              tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells=list(cells.values()); ans=[]
    for blocks in product(*(permutations(c) for c in cells)):
        t=list(range(sum(map(len,cells))))
        for c,b in zip(cells,blocks):
            for i,j in zip(c,b): t[i]=j
        def im(q): return mask(t[i] for i in pts(q))
        if all(im(q) in G for q in G) and all(im(q) in A for q in A): ans.append(tuple(t))
    return ans

@lru_cache(None)
def red_orders(S):
    G,A=S; n=sum(g.bit_count() for g in G); M=len(A); nv=0; cnf=[]
    group={i:h for h,q in enumerate(G) for i in pts(q)}
    ev={(i,j):h for h,q in enumerate(A) for i in pts(q) for j in pts(q) if i!=j}
    def var():
        nonlocal nv
        nv+=1; return nv
    def order(n):
        o={}
        for i,j in C(range(n),2):
            u=var(); o[i,j]=u; o[j,i]=-u
        for i,j,k in C(range(n),3):
            u,v,w=o[i,j],o[j,k],o[k,i]; cnf.extend(((u,v,w),(-u,-v,-w)))
        return o
    O=order(len(G)); T=order(M); Y={}
    for q in G:
        pp=pts(q)
        for (i,j),v in order(len(pp)).items(): Y[pp[i],pp[j]]=v
    def before(i,j): return -Y[i,j] if group[i]==group[j] else O[group[i],group[j]]
    aa=aut(S)
    for i in range(n):
        cnf.extend((before(i,j),) for j in {g[i] for g in aa}-{i})
        aa=[g for g in aa if g[i]==i]
    for e,q in enumerate(A):
        for k in range(n):
            if q>>k&1: continue
            v=var()
            for i in pts(q):
                if group[i]==group[k]:
                    z=Y[i,k]; cnf.extend(((-v,z),(v,-z)))
                else:
                    z=O[group[i],group[k]]; w=T[ev[i,k],e]
                    cnf.extend(((-z,-v,w),(-z,v,-w),(z,-v,-w),(z,v,w)))
    keep=sorted({abs(v) for dic in (O,Y) for v in dic.values()})
    out=[]; all_orbits=set(); old_orbits=set()
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while sol.solve():
            m=set(sol.get_model())
            p=tuple(sorted(range(n),key=lambda i:sum(before(j,i) in m for j in range(n) if j!=i)))
            orb=lambda w:min(tuple(g[i] for i in w) for g in aut(S))
            lo,hi=orb(p),orb(p[::-1])
            key=min(lo,hi); all_orbits.add(key)
            if p<=hi: old_orbits.add(key)
            out.append(tuple(tuple(i for i in p if group[i]==h) for h in
                             sorted(range(len(G)),key=lambda h:min(p.index(i) for i in pts(G[h])))))
            sol.add_clause([-v if v in m else v for v in keep])
    return tuple(sorted(out)),len(all_orbits-old_orbits)

cpp=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
struct Search{
 int n,m,K,N,A,B,rf[30],bf[30],sig[9][6],dup[9]{},classes[9]{},rpair[16][16],bpair[6][6];
 int p[16],ip[16],terminal[16],cap[6],uns,canonical,status=0;
 long long visits=0,limit;
 void rev(int a,int b){std::reverse(p+a,p+b+1);}
 void slice(int a,int v,int rm,int bm,int needE,int needR,int avail,bool hit){
  if(status)return;
  if(a==N){
   if(uns&&!hit)return;
   for(int j=0;j<m;j++)--cap[j];
   step(rm,bm,needE,needR,avail^(1<<v),0);
   for(int j=0;j<m;j++)++cap[j];
   return;
  }
  int red=0,blue=0;
  for(int b=a;b<N&&!status;b++){
   if(b>a&&ip[p[b-1]]>=ip[p[b]])break;
   int t=p[b];if(t<n)red|=1<<t;else blue|=1<<(t-n);
   if(!red)continue;
   if(!blue){
    if(b==a){slice(a+1,v,rm,bm,needE,needR,avail,hit);continue;}
    int e=rpair[p[a]][p[a+1]];
    if(e<0||rf[e]!=red||!(rm>>e&1))continue;
    rev(a,b);slice(b+1,v,rm^(1<<e),bm,needE,needR,avail,true);rev(a,b);
   }else if(pc(red)==1){
    if(sig[v][bit(blue)]!=blue)continue;
    rev(a,b);slice(b+1,v,rm,bm,needE,needR&~red,avail,hit);rev(a,b);
   }else break;
  }
 }
 void step(int rm,int bm,int needE,int needR,int avail,int last){
  if(status)return;
  if(++visits>limit){status=-1;return;}
  if(!rm&&!bm&&!avail&&!needE&&!needR&&std::equal(p,p+N,terminal)){
   status=1;return;
  }
  int left=pc(avail),capacity=0,redslots=0,possibleRedOwners=pc(bm);
  for(unsigned v=avail;v;v&=v-1){
   int g=classes[bit(v)];redslots+=n-g;possibleRedOwners+=g;
  }
  if(uns&&(pc(rm)<left+pc(needE)||pc(needR)>possibleRedOwners))return;
  for(int j=0;j<m;j++){
   int c=cap[j]-left;
   for(unsigned q=bm;q;q&=q-1)c-=(bf[bit(q)]>>j)&1;
   if(c<((needE>>j&1)?2:0))return;capacity+=c;
  }
  int cost=0;for(unsigned q=rm;q;q&=q-1)cost+=pc(rf[bit(q)]);
  if(cost>redslots+capacity)return;
  for(int a=0;a<N-1&&!status;a++){
   int red=0,blue=0;
   for(int b=a;b<N&&!status;b++){
    if(b>a&&ip[p[b-1]]>=ip[p[b]])break;
    int t=p[b];if(t<n)red|=1<<t;else blue|=1<<(t-n);
    if(!red||!blue)continue;
    int r=pc(red),s=pc(blue);if(r>1&&s>1)break;
    if(canonical&&b<last)continue;
    int rm2=rm,bm2=bm,e2=needE,r2=needR;
    if(r>1){
     int e=rpair[bit(red)][bit(red&(red-1))];
     if(e<0||!(rm>>e&1)||rf[e]!=red)continue;
     rm2^=1<<e;e2&=~blue;
    }else if(s>1){
     int e=bpair[bit(blue)][bit(blue&(blue-1))];
     if(e<0||!(bm>>e&1)||bf[e]!=blue)continue;
     bm2^=1<<e;r2&=~red;
    }
    bool ok=true;for(int j=0;j<m;j++)if(blue>>j&1){cap[j]-=r;if(cap[j]<left)ok=false;}
    if(ok){rev(a,b);step(rm2,bm2,e2,r2,avail,a);rev(a,b);}
    for(int j=0;j<m;j++)if(blue>>j&1)cap[j]+=r;
   }
  }
  for(unsigned v=avail;v&&!status;v&=v-1){
   int t=bit(v);if(!(dup[t]&avail))slice(0,t,rm,bm,needE,needR,avail,false);
  }
 }
 void run(const int*x,const int*y,int u,int canon,long long lim){
  n=*x++;m=*x++;K=*x++;A=*x++;B=*x++;N=n+m;uns=u;canonical=canon;limit=lim;
  if(n>9||m>5||K>9||A>=30||B>=30){status=-2;return;}
  std::memset(rpair,-1,sizeof rpair);std::memset(bpair,-1,sizeof bpair);
  for(int h=0;h<A;h++){rf[h]=*x++;for(int i=0;i<n;i++)if(rf[h]>>i&1)
   for(int j=0;j<n;j++)if(rf[h]>>j&1)rpair[i][j]=h;}
  for(int h=0;h<B;h++){bf[h]=*x++;for(int i=0;i<m;i++)if(bf[h]>>i&1)
   for(int j=0;j<m;j++)if(bf[h]>>j&1)bpair[i][j]=h;}
  for(int v=0;v<K;v++){
   for(int j=0;j<m;j++){int q=sig[v][j]=*x++;classes[v]+=bit(q)==j;}
   for(int w=0;w<v;w++)if(std::equal(sig[v],sig[v]+m,sig[w]))dup[v]|=1<<w;
  }
  int roots=*y++;
  while(roots--&&!status){
   for(int j=0;j<N;j++){p[j]=*y++;ip[p[j]]=j;}
   for(int j=0;j<N;j++)terminal[j]=*y++;
   std::fill(cap,cap+m,n);
   step((1<<A)-1,(1<<B)-1,u?(1<<m)-1:0,u?(1<<n)-1:0,(1<<K)-1,0);
  }
 }
};
extern "C" int run(const int*x,const int*y,int u,int canon,long long lim,long long*nn){
 Search s{};s.run(x,y,u,canon,lim);*nn=s.visits;return s.status;
}
'''
tmp=TemporaryDirectory(); dr=Path(tmp.name)
(dr/"audit.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++14","-shared","-fPIC",str(dr/"audit.cpp"),"-o",str(dr/"audit.so")],check=True)
I=ct.c_int; LL=ct.c_longlong; fn=ct.CDLL(str(dr/"audit.so")).run
fn.argtypes=[ct.POINTER(I),ct.POINTER(I),I,I,LL,ct.POINTER(LL)]

@lru_cache(None)
def prepare(S,Z):
    G,A=S; H,B=Z; n=sum(g.bit_count() for g in G)
    v=max(H,key=int.bit_count); ext=pts(sum(H)^v); m=len(ext)
    def ex(q): return mask(j for j,i in enumerate(ext) if q>>i&1)
    oth=[ex(q) for q in B if not q&v]
    sig=[next(ex(q) for q in B if q>>i&1 and q>>j&1) for i in pts(v) for j in ext]
    words=[n,m,v.bit_count(),len(A),len(oth),*A,*oth,*sig]
    gs=[tuple(pts(ex(q))) for q in H if q!=v]
    aa=[tuple(ext.index(g[i]) for i in ext) for g in aut(Z) if all(v>>g[i]&1 for i in pts(v))]
    blue=[]
    for u in permutations(gs):
        for g in product(*(permutations(t) for t in u)):
            p=sum(g,())
            if p==min(tuple(z[i] for i in p) for z in aa):
                blue.append(tuple(tuple(n+j for j in t) for t in g))
    return (I*len(words))(*words),tuple(blue)

def roots(r,b):
    arr=[]
    for redpos in C(range(len(r)+len(b)),len(r)):
        ss=set(redpos); rr=iter(r); bb=iter(b)
        g=[next(rr) if h in ss else next(bb) for h in range(len(r)+len(b))]
        arr.append(sum(g,())+sum(reversed(g),()))
    return arr

def run(w,arr,budget,safe=False,canonical=True):
    ws=[len(arr),*(i for p in arr for i in p)]; nn=LL()
    res=fn(w,(I*len(ws))(*ws),int(not safe),int(canonical),budget,ct.byref(nn))
    assert res in (-1,0,1)
    return res,nn.value

def st(P):
    def d(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    p=(1,0,0)
    return (tuple(sorted({mask(i for i,x in enumerate(P) if not d(p,q,x)) for q in P})),
            tuple(sorted({mask(i for i,x in enumerate(P) if not d(q,r,x)) for q,r in C(P,2) if d(p,q,r)})))
ctrl=(st([(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)]),
      st([(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]))
for S,Z in (ctrl,ctrl[::-1]):
    w,bs=prepare(S,Z)
    assert any(run(w,roots(r,b),6000000,True,False)[0]==1 for r,b in product(red_orders(S)[0],bs))
print("Explicit terminal permutations reached in both real controls.",flush=True)
start=monotonic(); jobs=[]
for a,b in pairs:
    def choice(r,z):
        w,bs=prepare(D[r],D[z]); rs,_=red_orders(D[r])
        return len(rs)*len(bs),r,z
    _,r,z=min(choice(r,z) for r,z in set(((a,b),(b,a))) if max(x.bit_count() for x in D[z][0])>=5)
    w,bs=prepare(D[r],D[z]); rs,miss=red_orders(D[r])
    jobs.append((len(rs)*len(bs),a,b,r,z,rs,bs,w))
print("Reflection orbits omitted by the old test, by used red type:",
      {j:red_orders(D[j])[1] for j in sorted({v[3] for v in jobs})},flush=True)
stats=Counter(); closed=[]; partial=[]; cert=sha256()
for _,a,b,r,z,rs,bs,w in sorted(jobs):
    finished=True; rootcount=nn=0
    for ro,bo in product(rs,bs):
        if monotonic()-start>244: finished=False;break
        arr=roots(ro,bo)
        ans,n=run(w,arr,5000000);nn+=n;stats[ans]+=1
        if ans==-1:
            for j in range(0,len(arr),5):
                ans,n=run(w,arr[j:j+5],12000000);nn+=n;stats[ans]+=1
                if ans or monotonic()-start>246: break
            else: ans=0
        if ans or monotonic()-start>246:
            finished=False
            if ans==1: print("Unexpected complete wiring",a,b,ro,bo,flush=True)
            break
        rootcount+=len(arr)
    if finished:
        closed.append((a,b));cert.update(repr((a,b,r,z,rootcount,nn)).encode())
        print("Replayed",a,b,"red chart",r,"unreflected merged orders",rootcount,"nodes",nn,flush=True)
    else: partial.append((a,b))
print("Distinct pairs replayed",len(closed),"not replayed",partial,
      "outcomes",dict(stats),"digest",cert.hexdigest(),"seconds",round(monotonic()-start,1))
print("Nested counts from the runs (pairs, not covers):",
      7139,2988,1786,1373,1373-(40+31+3+10+164+1066+37+5+17))
tmp.cleanup()
```
