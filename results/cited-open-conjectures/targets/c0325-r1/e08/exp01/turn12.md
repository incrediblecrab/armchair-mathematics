```python
from itertools import combinations as C, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, zlib, struct, ctypes as ct, subprocess, shutil
from pysat.solvers import Solver

# Enumerate a single merged wiring, not independent pairwise path choices.
# Every nonsimple crossing is one specified monochromatic secant plus ONE
# wire of the opposite color. Every other crossing is an ordinary RB swap.
# Within each template the order of intersecting events is fixed; disjoint
# events remain free to commute.
def bits(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(xs): return sum(1<<int(i) for i in xs)

@lru_cache(None)
def templates(S,cut_first):
    G,A=S; n=sum(g.bit_count() for g in G); M=len(A)
    cg={i:h for h,q in enumerate(G) for i in bits(q)}
    pl={(i,j):h for h,q in enumerate(A) for i in bits(q) for j in bits(q) if i!=j}
    cells=defaultdict(list)
    for i in range(n):
        cells[G[cg[i]].bit_count(),tuple(sorted(q.bit_count() for q in A if q>>i&1))].append(i)
    cells=list(cells.values()); autos=[]
    for pp in product(*(permutations(c) for c in cells)):
        g=list(range(n))
        for c,p in zip(cells,pp):
            for i,j in zip(c,p): g[i]=j
        def image(q): return mask(g[i] for i in bits(q))
        if all(image(q) in G for q in G) and all(image(q) in A for q in A):
            autos.append(g)
    f=[]; nv=0
    def var():
        nonlocal nv
        nv+=1; return nv
    def order(n):
        o={}
        for i,j in C(range(n),2):
            z=var(); o[i,j]=z; o[j,i]=-z
        for i,j,k in C(range(n),3):
            u,v,w=o[i,j],o[j,k],o[k,i]
            f.extend(((u,v,w),(-u,-v,-w)))
        return o
    O=order(len(G)); T=order(M); Y={}
    for q in G:
        pp=bits(q)
        for (i,j),v in order(len(pp)).items(): Y[pp[i],pp[j]]=v
    if cut_first:
        h=max(range(len(G)),key=lambda i:G[i].bit_count())
        f.extend((O[h,k],) for k in range(len(G)) if k!=h)
        autos=[g for g in autos if all(G[h]>>g[i]&1 for i in bits(G[h]))]
    # Normalize labels by the total order at x=-infinity, top to bottom.
    for i in range(n):
        for j in {g[i] for g in autos}-{i}:
            f.append(((-Y[i,j] if cg[i]==cg[j] else O[cg[i],cg[j]]),))
        autos=[g for g in autos if g[i]==i]
    for e,q in enumerate(A):
        for k in range(n):
            if q>>k&1: continue
            side=var()
            for i in bits(q):
                if cg[i]==cg[k]:
                    z=Y[i,k]; f.extend(((-side,z),(side,-z)))
                else:
                    z=O[cg[i],cg[k]]; w=T[pl[i,k],e]
                    f.extend(((-z,-side,w),(-z,side,-w),(z,-side,-w),(z,side,w)))
    keep={abs(v) for dic in (O,Y) for v in dic.values()}
    keep.update(abs(T[e,d]) for e,d in C(range(M),2) if A[e]&A[d])
    out=[]
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            gs=sorted(range(len(G)),key=lambda i:sum(O[j,i] in m for j in range(len(G)) if j!=i))
            groups=tuple(tuple(sorted(bits(G[h]),key=lambda i:sum(Y[i,j] in m for j in bits(G[h]) if j!=i))) for h in gs)
            pred=tuple(mask(d for d in range(M) if d!=e and A[d]&A[e] and T[d,e] in m) for e in range(M))
            out.append((groups,pred))
            s.add_clause([-v if v in m else v for v in sorted(keep)])
    return tuple(sorted(out))

cpp=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U=uint64_t;
struct Engine {
 int R,N,M,unsafe,slack,red,all;
 int ev[40],sz[40],which[20][20],p[20],ip[20],freec[20];
 int rg[12],bg[12],nr,nb,trace[200],answer[200];
 U pred[40],allE;
 long long limit,nodes=0,roots=0;
 int depth=0,signal=0;
 void dfs(U done,int un,int rem,int last,int d){
   if(signal)return;
   if(++nodes>limit){signal=-1;return;}
   if(done==allE && rem==0){
      if(!unsafe||!un){signal=1;depth=d;std::copy(trace,trace+d,answer);}
      return;
   }
   for(int a=0;a<N-1 && !signal;++a){
      int i=p[a],j=p[a+1];
      if(ip[i]>=ip[j])continue;
      int mix=(i<R)!=(j<R);
      if(mix && rem && a+1>=last &&
         freec[i]>(unsafe && (un>>i&1)?2:0) &&
         freec[j]>(unsafe && (un>>j&1)?2:0)){
         --freec[i];--freec[j];std::swap(p[a],p[a+1]);trace[d]=a*32+2;
         dfs(done,un,rem-1,a,d+1);
         std::swap(p[a],p[a+1]);++freec[i];++freec[j];
      }
      if(signal || a+2>=N)continue;
      int k=p[a+2];
      if(ip[j]>=ip[k])continue;
      int e=!mix?which[i][j]:((i<R)==(k<R)?which[i][k]:which[j][k]);
      if(e<0 || ((done>>e)&1) || (pred[e]&~done))continue;
      int end=a+sz[e]; if(end>=N || end<last)continue;
      int block=(1<<i)|(1<<j)|(1<<k);
      bool ok=true;
      for(int l=a+3;l<=end;++l){
         if(ip[p[l-1]]>=ip[p[l]]){ok=false;break;}
         block|=1<<p[l];
      }
      if(!ok || (block&ev[e])!=ev[e])continue;
      int u=__builtin_ctz((unsigned)(block^ev[e]));
      if((u<R)==(bool)(ev[e]&red) || freec[u]<sz[e])continue;
      freec[u]-=sz[e];std::reverse(p+a,p+end+1);trace[d]=a*32+sz[e]+1;
      dfs(done|(U(1)<<e),un&~(1<<u),rem,a,d+1);
      std::reverse(p+a,p+end+1);freec[u]+=sz[e];
   }
 }
 int initial[20],winning[20];
 void merge(int a,int b,int k){
   if(signal)return;
   if(a==nr && b==nb){
      ++roots;
      for(int i=0;i<N;++i){p[i]=initial[i];ip[p[i]]=i;}
      dfs(0,unsafe?all:0,slack,-1,0);
      if(signal==1)std::copy(initial,initial+N,winning);
      return;
   }
   if(a<nr){
      int v=rg[a],l=k;
      // The initial labels within each group were permuted by the caller.
      while(v){int t=__builtin_ctz((unsigned)v);initial[l++]=t;v&=v-1;}
      merge(a+1,b,l);
   }
   if(b<nb && a>0 && !signal){
      int v=bg[b],l=k;
      while(v){int t=__builtin_ctz((unsigned)v);initial[l++]=t;v&=v-1;}
      merge(a,b+1,l);
   }
 }
};
extern "C" int run(int R,int N,int M,int nr,int nb,const int* ev,
 const U* pred,const int* groups,int unsafe,long long limit,long long* stat,int* wit){
 Engine x{}; x.R=R;x.N=N;x.M=M;x.unsafe=unsafe;x.limit=limit;
 x.red=(1<<R)-1;x.all=(1<<N)-1;x.allE=(U(1)<<M)-1;x.nr=nr;x.nb=nb;
 std::copy(groups,groups+nr,x.rg);std::copy(groups+nr,groups+nr+nb,x.bg);
 std::memset(x.which,-1,sizeof(x.which));x.slack=R*(N-R);
 for(int j=0;j<N;++j)x.freec[j]=j<R?N-R:R;
 for(int h=0;h<M;++h){
    x.pred[h]=pred[h];x.ev[h]=ev[h];x.sz[h]=__builtin_popcount((unsigned)ev[h]);
    x.slack-=x.sz[h];
    for(int i=0;i<N;++i)if(ev[h]>>i&1){
       --x.freec[i];
       for(int j=0;j<N;++j)if(ev[h]>>j&1)x.which[i][j]=h;
    }
 }
 if(x.slack>=0)x.merge(0,0,0);
 stat[0]=x.nodes;stat[1]=x.roots;
 if(x.signal==1){
   wit[0]=x.depth;std::copy(x.winning,x.winning+N,wit+1);
   std::copy(x.answer,x.answer+x.depth,wit+1+N);
 }
 return x.signal;
}
'''
tmp=TemporaryDirectory()
src=Path(tmp.name)/"wire.cpp"; lib=Path(tmp.name)/"wire.so"; src.write_text(cpp)
compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler,"No local C++ compiler for finite wiring DFS"
subprocess.run([compiler,"-O3","-std=c++14","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
fn=ct.CDLL(str(lib)).run
ci,cu,cl=ct.c_int,ct.c_uint64,ct.c_longlong
fn.argtypes=[ci]*5+[ct.POINTER(ci),ct.POINTER(cu),ct.POINTER(ci),ci,cl,ct.POINTER(cl),ct.POINTER(ci)]
fn.restype=ci

def prepare(S,Z,t,u):
    rg,rpred=t; bg,bpred=u
    R=sum(map(len,rg)); N=R+sum(map(len,bg))
    labels=tuple(i for g in rg for i in g)+tuple(i+R for g in bg for i in g)
    rev={i:j for j,i in enumerate(labels)}
    arr=[mask(rev[i+c] for i in bits(q)) for c,A in ((0,S[1]),(R,Z[1])) for q in A]
    pred=rpred+tuple(q<<len(rpred) for q in bpred)
    groups=[mask(rev[i+c] for i in g) for c,gg in ((0,rg),(R,bg)) for g in gg]
    return (R,N,len(arr),len(rg),len(bg),(ci*len(arr))(*arr),(cu*len(pred))(*pred),
            (ci*len(groups))(*groups)),labels

def branch(S,Z,t,u,budget,unsafe):
    args,labels=prepare(S,Z,t,u); stat=(cl*2)(); wit=(ci*220)()
    res=fn(*args,int(unsafe),budget,stat,wit)
    if res==1:
        R,N=args[:2]; p=[labels[k] for k in wit[1:1+N]]; initial=tuple(p)
        seen=set(); owner=[[],[]]; record=[]
        for code in wit[1+N:1+N+wit[0]]:
            a,k=divmod(code,32); seg=p[a:a+k]
            assert len(seg)==k and all(tuple(sorted(t)) not in seen for t in C(seg,2))
            seen.update(tuple(sorted(t)) for t in C(seg,2))
            red=[i for i in seg if i<R]; blue=[i-R for i in seg if i>=R]
            assert min(len(red),len(blue))==1
            if len(red)>1: owner[0].append((mask(red),blue[0]))
            if len(blue)>1: owner[1].append((mask(blue),red[0]))
            record.append(tuple(seg)); p[a:a+k]=reversed(seg)
        for c,A in enumerate((S[1],Z[1])):
            assert sorted(q for q,j in owner[c])==sorted(A)
            if unsafe: assert len(set(j for q,j in owner[c]))==(N-R if c==0 else R)
        assert all((i,j) in seen for i in range(R) for j in range(R,N))
        return res,stat[0],stat[1],(initial,record,owner)
    return res,stat[0],stat[1],None

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def st(p,P):
    G={mask(i for i,x in enumerate(P) if not det(p,q,x)) for q in P}
    A={mask(i for i,x in enumerate(P) if not det(q,r,x)) for q,r in C(P,2) if det(p,q,r)}
    return tuple(sorted(G)),tuple(sorted(A))
p=(1,0,0)
ctrl=(st(p,[(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)]),
      st(p,[(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]))
for S,Z in (ctrl,ctrl[::-1]):
    assert any(branch(S,Z,t,u,200000,False)[0]==1
               for t,u in product(templates(S,True),templates(Z,False)))
print("Merged sweeps recovered and replayed for both rational control color orders.",flush=True)

shards=[
("df0a00d97693c1b60ed4d65801759658231bd6fc70c9f56930b389a6af401d14",r"""c-mEyO-~b16o%h3cRKB~2rV;|k1}Y`Dj*9Zq?(isN)!wWWyO+2HvR|~8e<G0L>DG5#rOkiT)Odl=Pz)hdl!v~2^$liJFONMPv-VL?>YC}b8k=Tdg3&ub=_A%6`j?0ZP~tUCV?hcdu<HWYv)p@A&qKPVP8G6xisLrDwiuqwvc<S=-x5Ud9*d^n+>#LJ!G|`M+$QFv$pNfM(e#D4*O28e$4`%)<-MogzCDbJzcgpGfp)s?pl<q3wkGK&+OEq)37e+t%_vNYfCTCcZoEKtm^^4ia7qpd}LuUpxfR5bYJV|l4(RnufLX@Qq6M80OiQWmz}2bGe%0()P^3aY+cKiLtJZ|$*7j#8N}|k9P@0F6%yIdfx5QW3i$e|^s032pzjK7;Ck8$*?o@P0%p*2dcAweduR12uehii*0DQnrztux=Hll(udCX}d)N+Gb;uth?)6Rk(GFSfFq47%J$lD}xBZ>oRFu2t^&wZaVyvQL6*?BIxPFD=KfULEwGwiZJ9^A4qkOK{xVde6X|HcPs>J$cCC+k@zP9P{2~$e#%kz*koylj*teKlh+(7^#6rc<h7*_9os!)RjQm8`%W_SY*CZVAcHA>VdQKLj|2`xs8@x<scdW<(lA7alT`Th$~h6)VB2vng438YYm2Cp#U-3rQ3ff1-e4H8J94h^Q^|8f5PPeMcEFhws@@;6d|2&$061o-&0GCUc%8NQ6%4E+ywQD%4"""),
("7136c9c14a33c7945713170607c3aad0bcc30d9b43927f493da0f27338ad5567",r"""c-mc&KTE?<6vfYdNt&jusd-I`iVFU#wvL7@?ckpx2>A#OqTuF-P((z;O<cRWIqT@Gvx}2opo`$(;K@sCtHU9@-+A}s-Fxduv_c616kL4EYG|PXjV;(HBSHgT(lTrtr(<lLtcx><jM#gmuz)wQ3^~T<hJ_G|%u=Y*FUJZ6^jT5EELPCMTx`?t;*vS;fbQV}CF#q2EWBIzLvItCiEDg`5{FL4Z+Po2kwI=w_S?fhMVP@7Qk=B&wCvnK6Fa!ZqhZc3OYy`y>mO4c3kNtiFC5Zmr1Bt#ol$)gyG%UljMwMvV~l0w3KhBE%$bckra6ZcFFhMmST<AUwAlY^Px#II5>8%G7UfV?b_W!>u_8Pw<OW^Jqe4y}+?PvvREP<leP;N~@R{K=!)L}Md0-@F{{g*#UO-QiX);Zw$uwDwcOzs|@bCkrtUU|""")]
D={}
for h,s in shards:
    raw=zlib.decompress(base64.b85decode(s)); assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw))
    for _ in range(next(words)):
        a=next(words); G=[next(words) for _ in range(next(words))]; A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in bits(511^sum(G)))
        for i,j in C(range(9),2):
            q=(1<<i)|(1<<j)
            if not any(x&q==q for x in G+A): A.append(q)
        D[a]=tuple(sorted(G)),tuple(sorted(A))
pairs=[(4940,11296),(4940,11301),(4940,13335),(4940,15362),(5597,15362),(7643,15362),(7867,15357),(7867,15362),(11306,11296),(11306,13335),(13962,11296),(13962,11301),(14320,15357),(14320,15362),(15360,5639),(15360,13973),(15459,15362),(15587,15362),(4940,4935),(4940,13973),(4940,15209),(11306,4935),(11306,13966),(11306,13973),(13342,13973),(13962,4935),(13975,13973),(13975,41165),(15213,13973),(4940,13966),(13342,13341),(13962,13966),(13975,13341),(15213,13341),(5597,5163),(15459,5163),(5597,5159),(5597,5162)]
start=monotonic()
jobs=[]
for a,b in pairs:
    def cost(r,z):
        return len(templates(D[r],True))*len(templates(D[z],False))
    r,z=min(((a,b),(b,a)),key=lambda q:cost(*q))
    jobs.append((cost(r,z),a,b,r,z))
print("Template-pair counts range:",min(x[0] for x in jobs),max(x[0] for x in jobs),
      "setup seconds",round(monotonic()-start,1),flush=True)
closed=[]; unknown=[]; steps=roots=tried=0
for count,a,b,r,z in sorted(jobs):
    if monotonic()-start>244: unknown.append((a,b)); continue
    for t,u in product(templates(D[r],True),templates(D[z],False)):
        if monotonic()-start>244: break
        res,n,rr,w=branch(D[r],D[z],t,u,3500000,True)
        steps+=n; roots+=rr; tried+=1
        if res:
            if res==1: print("WIRING survivor",r,z,D[r],D[z],w,flush=True)
            break
    else:
        closed.append((a,b))
        if len(closed)%5==1: print("All-order UNSAT",len(closed),"last",a,b,"nodes",steps,flush=True)
        continue
    unknown.append((a,b))
print("Exhausted",len(closed),closed)
print("Outstanding",len(unknown),unknown)
print("Template branches",tried,"merged initial orders",roots,"DFS nodes",steps,"elapsed",round(monotonic()-start,1))
tmp.cleanup()
```
