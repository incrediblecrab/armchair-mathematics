```python
# Fix a projective orientation of the blue skeleton. A prospective red
# point is described by its signs on *every* blue-blue or blue-p secant.
# At each blue point these signs must form a sector of its line pencil.
# Two red points must share a blue or p on their join. Test not just the
# common sector there, but also all bracket signs forced by their owned
# blue secants. Then glue eight such extensions to the actual red skeleton.
import base64,zlib,hashlib,subprocess,ctypes as ct
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import combinations,accumulate,permutations
from collections import Counter,defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

packed=r"""c-ozmZERCz6vz2LPw&ff@7mhZt!d|I)^&B`C1axyHrJ8Wy<%Y$h9EM>kYKVv1_lKbViW~mh*MMsg9V}l`2YfoMiD|n3@!v>bP_ZKAs~Uc1Qd+O2R?Y7d)sa#8iTh<&+q@7bDp<*&Yh%d-lkNrCOBTxyiYEu2^NrjAJM7)B7z;rn;(vATDYVmSYzmEyIj>eE89gs9NM373e_|`gYc<Z+LonZa&6i(#kSKE4rw{Lll2ub8J|oAt6n0Tn%$}%ghFr>Ux32fsummtIo<;Wx-&47pa;=ev?bH%L$E4bqGzByJ+z>Z(tn|CxNVzj>(au6V%cKa#4X&0=@j{aV9W?TTN2YHS9a9AV8Q&*$FPTbQ4^Y{x)kpoY)6IeGL3N8(@z9+mw(LUz#6&$=Kht7(LyMpcxP*!q{6zT713&Cv^P?Jg^656MB|;YF%6nU8*vpxIXu{WmDzAAGt`SWv4j%b1@Yw%=Y?44d+wNY1OY{9JPeQUvU@O>2+iv;wqYY$cB58`Uc7^rZg@_^R(&Wxj#<k{JRaSLZY(N0MxG)gx9J3`K4TqOKFbOX;)1DPqu~$|eO6RjT_Q2g{{vpf3jf06FzBs$KS(e7Dg?>BQmrnn&9dd8cj4KO7w7gsh&1j-;~Q4SQLL;whNgF6)dEjf3(r&w&r}QdO|b`>X+nEsdV(hKN4r_^PPF&P*^<S35&Z_nC1#2J2wp(RVMgmGPof_&wM*92Z5C6z<)-E}bhAZ;=VU##Rei|nx3DxV`b)a0qPlSc;j_@P;*R9QR3@!?yO?TY=PtS2Y0M6Og)l8A>xq{Z3)9Tc-^z-Pp?!^R2FKSAvdHtV(8N(+M?Y<$OVVX~Tf(W1-h;O=V-o@`s#Bde#42_`a|-9DSo<wDb3u3lOB*+VE|>TdX5mL5;S0>1v+5KsGvRcWmQ!#34$oe0I*WbzrP=_J?H=E-Sm8Sl;Zmklw@sUL0Y5R*rTHo+uAH0P3}2mH$roAIb&4?qp2RcDzQaX|@jLxZ&!t*dj7``zewT@UE?oXdRVto3ggeZzi+zaAZdhkp<^J+@R75K`z!+B5k|Xiga19mVI-PnUz7;n~d33ukBEF!osl;gC06BURR}gV66&dser)7pqjK!)%_6L50ZZ*;nt3D^&MwIU1+p%7^TIm4aLRXt@rmGGM2l$+3YO9<_!_Dy{>?WgFcknT~_pw<Tg57sFSVibGOvwvF2l4PWM4I$mS2SMHi!H2=Su9T#4jQ?>f;!n?iMEOBL`HN|>**QMgJjmR3o<G<(6D|8VfQ$~Q2Y#97EibUk;ik!G+v|qd=4Ye7f8%0e`+5hgG^+_oh%=~tt_7b#RQCSE%m~eFm5oNL~4+QS8sp_cno)901d0okKi3lFA9j{+I!$Xa#5^=M9h2}*YUIb(s1ib!|6+-46v0c;Z<$36YMVcmyJ?6<YNGwDFh4-FwQNK591)=U<`_bK**mW$`n=<%j7c1OwKs_k9-<of(PszIB8X;Gli=;8W^L=9CF?X545ERi?$Z9{)C`4ixpPL?86M}S)&};T>EikfUyyl*)byn?T53B!}ck1>KR^@lTpbVP?)JRn9ROR2*)VFD>K5S@`r|loObfRPGLJV!RgHIn)_A84j*mgp=G3FDxG}f3L^%_{nN|k_g$?4jV@KqoX|@CAFq(Bj}-n5HLY7;"""
raw=zlib.decompress(base64.b85decode(packed))
assert hashlib.sha256(raw).hexdigest()=="93940aa29bbbe13d44398aa290246baa62561e58741a2319cf9bf41812b65836"
it=iter(raw)
def get():
    x=k=0
    while True:
        t=next(it);x|=(t&127)<<k
        if t<128:return x
        k+=7
def seq():return tuple(accumulate(get() for _ in range(get())))
rd,bd=([seq() for _ in range(get())] for _ in range(2))
jobs=[(i,j) for i in range(len(rd)) for j in seq()]
assert len(jobs)==597 and not list(it)
dr={5,16,23,31,35,36,38,39,45}
db={0,1,3,4,6,7,8,9,10,11,12,13,21,22,23,26,33,35,43,44,45,47,48,49,51,52,54,55,57,61,71,76,78,82,83,84,85,86,87,88,89,92}
live=defaultdict(list)
for k,(r,b) in enumerate(jobs):
    if r not in dr and b not in db:live[b].append((k,r))
assert sum(map(len,live.values()))==216
def flats(n,e):
    return sorted((*e,*(m for i,j in combinations(range(n),2)
                        if not any((t&(m:=(1<<i)|(1<<j)))==m for t in e))))
N=10
tr=list(combinations(range(N),3))
def orientations(e):
    L=flats(N,e)
    zero={a for a in tr if any(all(m>>i&1 for i in a) for m in L)}
    ids={a:i+1 for i,a in enumerate(a for a in tr if a not in zero)}
    chi={}
    for a in tr:
        for i,j,k in permutations(a):
            chi[i,j,k]=ids.get(a,0)*(-1 if ((i>j)+(j>k)+(i>k))%2 else 1)
    cs=[];gauge={}
    for a,v in ids.items():
        h=sum(1<<i for i in a)
        while h and h.bit_length() in gauge:h^=gauge[h.bit_length()]
        if h:gauge[h.bit_length()]=h;cs.append([v])
    nxt=len(ids);aux={}
    def prod(u,v):
        nonlocal nxt
        if not u or not v:return 0
        key=tuple(sorted((abs(u),abs(v))))
        if key not in aux:
            a,b=key;nxt+=1;t=nxt;aux[key]=t
            cs.extend([[-a,-b,t],[a,b,t],[a,-b,-t],[-a,b,-t]])
        return aux[key]*(1 if u*v>0 else -1)
    for i in range(N):
        for a,b,c,d in combinations((j for j in range(N) if j!=i),4):
            ts=[prod(chi[i,a,b],chi[i,c,d]),-prod(chi[i,a,c],chi[i,b,d]),prod(chi[i,a,d],chi[i,b,c])]
            ts=[z for z in ts if z]
            if ts:cs.extend([ts,[-x for x in ts]])
    with Solver(name="cadical195",bootstrap_with=cs) as sat:
        while sat.solve():
            m=set(sat.get_model())
            signs=[(1 if ids[a] in m else -1) if a in ids else 0 for a in tr]
            yield signs
            sat.add_clause([-ids[a]*z for a,z in zip(tr,signs) if z])

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}int lo(U x){return __builtin_ctz(x);}
const int n=10,all=(1<<n)-1;
V L;int D[n][n][n],flat[n][n],rat[n][n],aa[32],bb[32],nb;
U star[n],al,fin;
struct Pattern{U pos,neg;};vector<Pattern> pat[n];
struct Opt{U Z,P;int covered,slot[n],forced[n],coeff[n];};vector<Opt> opts;
vector<vector<int>> E;
int sig(const Opt&q,int l){return q.Z>>l&1?0:((q.P>>l&1)?1:-1);}
int side(const Opt&q,int a,int b){return rat[a][b]*sig(q,flat[a][b]);}
void save(U z,U p){
 U nz=al^z;if(!(p&(nz&-nz)))return;
 Opt q{};q.Z=z;q.P=p;
 for(int a=0;a<n;a++){
  U hit=star[a]&z;q.forced[a]=-1;
  if(!hit){
   U v=p&star[a];q.slot[a]=min(v,star[a]^v);continue;
  }
  assert(pc(hit)==1);q.covered|=1<<a;q.slot[a]=-1;
  int f=lo(hit),b=lo(L[f]^(1<<a)),k=lo(all^L[f]);
  q.forced[a]=f;
  q.coeff[a]=-side(q,a,k)*D[a][b][k]*rat[a][b];
  assert(q.coeff[a]);
 }opts.push_back(q);
}
void enumZ(U z){
 vector<Pattern> ok[n];
 for(int a=0;a<n;a++){
  for(auto h:pat[a])if((star[a]&~(h.pos|h.neg))==(star[a]&z))ok[a].push_back(h);
  if(ok[a].empty())return;
 }
 auto rec=[&](auto&&self,int rem,U p,U neg)->void{
  if(!rem){save(z,p);return;}
  int pick=-1,num=100;
  for(int t=rem;t;t&=t-1){int a=lo(t),c=0;
   for(auto h:ok[a])c+=!(h.pos&neg)&&!(h.neg&p);
   if(!c)return;if(c<num){pick=a;num=c;}
  }
  for(auto h:ok[pick])if(!(h.pos&neg)&&!(h.neg&p))
   self(self,rem^(1<<pick),p|h.pos,neg|h.neg);
 };rec(rec,all,0,0);
}
extern "C" int prepare(const int* ls,int nl,const int* ch,int maxcap){
 L=V(ls,ls+nl);nb=nl;assert(nl<31);al=(1u<<nl)-1;fin=0;opts.clear();
 int id=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
  int s=ch[id++];D[a][b][c]=D[b][c][a]=D[c][a][b]=s;D[a][c][b]=D[b][a][c]=D[c][b][a]=-s;
 }
 fill(star,star+n,0);
 for(int l=0;l<nl;l++){
  int m=L[l];if(!(m&512))fin|=1u<<l;
  int u=lo(m),v=lo(m&(m-1)),z=lo(all^m);aa[l]=u;bb[l]=v;
  for(int h=m;h;h&=h-1){
   int a=lo(h);star[a]|=1u<<l;
   for(int g=m^(1<<a);g;g&=g-1){int b=lo(g);flat[a][b]=l;rat[a][b]=D[a][b][z]*D[u][v][z];}
  }
 }
 for(int a=0;a<n;a++){
  set<pair<U,U>> unique;
  for(U t=star[a];t;t&=t-1){
   int h=lo(t),z=lo(L[h]^(1<<a));U p=0,m=0;
   for(U s=star[a]^(1u<<h);s;s&=s-1){
    int l=lo(s);assert(D[aa[l]][bb[l]][z]);(D[aa[l]][bb[l]][z]>0?p:m)|=1u<<l;
   }
   for(int g=0;g<2;g++,swap(p,m)){
    unique.emplace(p,m);unique.emplace(p|(1u<<h),m);unique.emplace(p,m|(1u<<h));
   }
  }
  pat[a].clear();for(auto[p,m]:unique)pat[a].push_back({p,m});
 }
 auto rec=[&](auto&&self,U t,U z,int used)->void{
  if(!t){if(z)enumZ(z);return;}
  int h=lo(t);self(self,t&(t-1),z,used);
  if(!(used&L[h])&&pc(used|L[h])<=maxcap)self(self,t&(t-1),z|(1u<<h),used|L[h]);
 };rec(rec,fin,0,0);
 int sz=opts.size();E.assign(sz,V(sz));
 for(int i=0;i<sz;i++)for(int j=0;j<i;j++){
  const auto&q=opts[i];const auto&s=opts[j];if(q.Z&s.Z)continue;
  int mask=0;
  for(int c=0;c<n;c++)if(q.slot[c]>=0&&q.slot[c]==s.slot[c]){
   int forced=0;bool ok=true;
   for(int a=0;a<n&&ok;a++){
    if(a==c)continue;
    int g=side(q,c,a);
    for(int h:{q.forced[a]>=0?q.coeff[a]*sig(s,q.forced[a]):0,
              s.forced[a]>=0?-s.coeff[a]*sig(q,s.forced[a]):0}){
     if(!h)continue;if(forced&&forced!=h*g){ok=false;break;}forced=h*g;
    }
   }
   if(ok)mask|=1<<c;
  }
  E[i][j]=E[j][i]=mask;
 }
 return sz;
}
int nodes;
extern "C" int search(const int*ls,int nl,int limit,int*out){
 int at[8][8],cap[8];V init(nl);
 for(int i=0;i<8;i++){int d=0;for(int l=0;l<nl;l++){
   int m=ls[l];init[l]=(m&256)?512:511;
   if(m>>i&1){d+=!(m&256);for(int j=0;j<8;j++)if(m>>j&1)at[i][j]=l;}
  }cap[i]=9-d;
 }
 vector<V> dom(8);for(int a=0;a<8;a++)for(int j=0;j<(int)opts.size();j++)if(pc(opts[j].covered)<=cap[a])dom[a].push_back(j);
 int chosen[8];fill(chosen,chosen+8,-1);nodes=0;
 auto dfs=[&](auto&&self,int rem,U free,const vector<V>&ds,const V&own)->int{
  if(++nodes>limit)return -1;
  if(!rem){
   if(free)return 0;int reachable=0;for(int m:own)reachable|=m;
   if((reachable&511)!=511)return 0;
   copy(chosen,chosen+8,out);return 1;
  }
  int a=-1;for(int t=rem;t;t&=t-1){int i=lo(t);if(a<0||ds[i].size()<ds[a].size())a=i;}
  for(int q:ds[a]){
   U left=free^opts[q].Z;int rr=rem^(1<<a);if(pc(left)<pc(rr))continue;
   V o=own;bool ok=true;
   for(int i=0;i<8;i++)if(chosen[i]>=0){int l=at[a][i];if(!(o[l]&=E[q][chosen[i]])){ok=false;break;}}
   if(!ok)continue;
   vector<V> ns(8);U available=0;
   for(int t=rr;t;t&=t-1){
    int i=lo(t);for(int v:ds[i]){
     if((opts[v].Z&left)!=opts[v].Z||!(E[q][v]&o[at[a][i]]))continue;
     bool yes=true;
     for(int j=0;j<8;j++)if(chosen[j]>=0&&!(E[v][chosen[j]]&o[at[i][j]])){yes=false;break;}
     if(yes){ns[i].push_back(v);available|=opts[v].Z;}
    }
    if(ns[i].empty()){ok=false;break;}
   }
   if(!ok||available!=left)continue;
   chosen[a]=q;int r=self(self,rr,left,ns,o);if(r)return r;chosen[a]=-1;
  }return 0;
 };return dfs(dfs,255,fin,dom,init);
}
'''
start=monotonic()
with TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared","s.cpp","-o","s.so"],cwd=p,check=True)
    lib=ct.CDLL(str(p/"s.so"))
    I=ct.c_int;A=lambda xs:(I*len(xs))(*xs)
    lib.prepare.argtypes=[ct.POINTER(I),I,ct.POINTER(I),I]
    lib.search.argtypes=[ct.POINTER(I),I,I,ct.POINTER(I)]
    reds=[flats(9,e) for e in rd]
    excluded=[];positive=set();unknown=set();done=[];cases=Counter()
    for b in sorted(live,key=lambda b:(-len(live[b]),b)):
        todo=dict(live[b]);ls=flats(N,bd[b])
        mc=max(9-sum((m>>i)&1 for m in reds[r] if not m&256) for r in todo.values() for i in range(8))
        count=mx=0;cut=False
        for sign in orientations(bd[b]):
            if monotonic()-start>252 or count>=1500:cut=True;break
            count+=1
            q=lib.prepare(A(ls),len(ls),A(sign),mc);mx=max(mx,q)
            for k,r in list(todo.items()):
                out=(I*8)()
                res=lib.search(A(reds[r]),len(reds[r]),50000,out)
                cases[res]+=1
                if res:
                    (positive if res==1 else unknown).add(k)
                    del todo[k]
            if not todo:break
        if not cut:
            excluded.extend(todo);done.append(b)
        print("blue",b,"orientations tried",count,"max red sign vectors",mx,
              "pairs excluded",0 if cut else len(todo),"of",len(live[b]),"cutoff",cut,flush=True)
        if monotonic()-start>252:break
    print("exhaustive sector obstructions",len(excluded),sorted(excluded))
    print("pairwise-sector survivors",len(positive),sorted(positive))
    print("budget-limited",len(unknown),"unresolved including unvisited",216-len(excluded)-len(positive))
    print("orientation/pair DFS outcomes",dict(cases))
```
