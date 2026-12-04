```python
import ctypes as ct
import hashlib
import itertools as it
import random
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

import numpy as np
from pysat.solvers import Minicard

# Keep a coupled window, then try to make the residual graphs matchable
# in *every* layer and link at both roots, not just in that window.
start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="s16-all-residuals-"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>
namespace {
using namespace std;
using K=uint64_t; using V=vector<int>;
K mix(K x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Map{
 vector<K> k; V v;size_t m,n=0;
 Map(size_t want=0){size_t s=256;while(s*7/10<want)s*=2;k.resize(s);v.resize(s);m=s-1;}
 size_t slot(K x,K h)const{size_t i=h&m;while(v[i]&&k[i]!=x)i=(i+1)&m;return i;}
 int get(K x,K h)const{return v[slot(x,h)];}
 void put(K x,int z){
  if((n+1)*10>7*(m+1)){Map t(n*2);for(size_t i=0;i<v.size();i++)if(v[i])t.put(k[i],v[i]);*this=move(t);}
  size_t i=slot(x,mix(x));assert(!v[i]);k[i]=x;v[i]=z;n++;
 }
 void del(K x,int z){
  size_t i=slot(x,mix(x));assert(v[i]==z);
  for(size_t j=(i+1)&m;v[j];j=(j+1)&m)if(((j-(mix(k[j])&m))&m)>=((j-i)&m)){v[i]=v[j];k[i]=k[j];i=j;}
  v[i]=0;n--;
 }
};
int A[120],B[120],invpin[2][16];
K tc(K x,int t){K d=((x>>A[t])^(x>>B[t]))&15;return x^(d<<A[t])^(d<<B[t]);}
int hd(K x,K y){K d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
int rankrel(K x,int h){
 int vis=0,r=16;
 for(int i=0;i<16;i++)if(!(vis>>i&1)){r--;int j=i;do{vis|=1<<j;j=invpin[h][(x>>(4*j))&15];}while(j!=i);}
 return r;
}
struct Var{K c,stamp=0;int wt=0,last=-1000000;bool on=false;};
vector<Var> vars;unordered_map<K,int> ids;vector<K> rows;
Map req,occ; V miss,pos;mt19937 gen;K epoch;int tick;
int id(K c){auto p=ids.emplace(c,int(vars.size()));if(p.second)vars.push_back(Var{c});return p.first->second;}
bool freec(K c){for(int t=0;t<120;t++){K x=tc(c,t);if(occ.get(x,mix(x)))return false;}return true;}
void setv(int z,bool on){
 auto &v=vars.at(z);assert(v.on!=on);v.on=on;v.wt=0;if(!on)v.last=tick;
 for(int t=0;t<120;t++){K x=tc(v.c,t),h=mix(x);int i=req.get(x,h)-1;
  if(on)occ.put(x,z);else occ.del(x,z);if(i<0)continue;
  if(on){assert(pos[i]>=0);int j=miss.back();miss[pos[i]]=j;pos[j]=pos[i];miss.pop_back();pos[i]=-1;v.wt++;}
  else{assert(pos[i]<0);pos[i]=miss.size();miss.push_back(i);}
 }
}
struct Move{K c=0;array<int,120>b{};int n=0,hits=0,loss=0,sc=-10000000;};
void owners(K c,Move &a,bool score){
 array<K,120>x,h;epoch++;
 for(int t=0;t<120;t++){x[t]=tc(c,t);h[t]=mix(x[t]);__builtin_prefetch(&occ.v[h[t]&occ.m],0,1);
  if(score)__builtin_prefetch(&req.v[h[t]&req.m],0,1);}
 for(int t=0;t<120;t++){if(score)a.hits+=bool(req.get(x[t],h[t]));int z=occ.get(x[t],h[t]);
  if(z&&vars[z].stamp!=epoch){vars[z].stamp=epoch;a.b[a.n++]=z;a.loss+=vars[z].wt;}}
}
struct Blossom{
 int n;vector<V> g;V mate,p,base,q;vector<char> use,bl;
 Blossom(int s):n(s),g(s),mate(s,-1),p(s),base(s),q(s),use(s),bl(s){}
 int lca(int a,int b){
  vector<char> mark(n);for(;;){a=base[a];mark[a]=1;if(mate[a]<0)break;a=p[mate[a]];}
  for(;;){b=base[b];if(mark[b])return b;b=p[mate[b]];}
 }
 void path(int v,int b,int c){
  while(base[v]!=b){bl[base[v]]=bl[base[mate[v]]]=1;p[v]=c;c=mate[v];v=p[mate[v]];}
 }
 bool aug(int root){
  fill(use.begin(),use.end(),0);fill(p.begin(),p.end(),-1);iota(base.begin(),base.end(),0);
  int lo=0,hi=0;q[hi++]=root;use[root]=1;
  while(lo<hi){int v=q[lo++];for(int u:g[v]){
   if(base[u]==base[v]||mate[u]==v)continue;
   if(u==root||(mate[u]!=-1&&p[mate[u]]!=-1)){
    int b=lca(v,u);fill(bl.begin(),bl.end(),0);path(v,b,u);path(u,b,v);
    for(int i=0;i<n;i++)if(bl[base[i]]){base[i]=b;if(!use[i]){use[i]=1;q[hi++]=i;}}
   }else if(p[u]<0){
    p[u]=v;if(mate[u]<0){while(u>=0){int pv=p[u],nu=pv<0?-1:mate[pv];mate[u]=pv;if(pv>=0)mate[pv]=u;u=nu;}return true;}
    u=mate[u];if(!use[u]){use[u]=1;q[hi++]=u;}
   }
  }}return false;
 }
 void solve(){
  for(int i=0;i<n;i++)if(mate[i]<0)for(int j:g[i])if(mate[j]<0){mate[i]=j;mate[j]=i;break;}
  for(int i=0;i<n;i++)if(mate[i]<0)aug(i);
 }
};
}
extern "C" void s_init(const uint64_t*r,int n,const uint64_t*w,unsigned seed){
 int t=0;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){A[t]=4*i;B[t++]=4*j;}
 for(int h=0;h<2;h++)for(int i=0;i<16;i++)invpin[h][(w[h]>>(4*i))&15]=i;
 req=Map(n);occ=Map(3400000);rows.assign(r,r+n);miss.resize(n);std::iota(miss.begin(),miss.end(),0);pos=miss;
 for(int i=0;i<n;i++)req.put(r[i],i+1);
 gen.seed(seed);vars.clear();ids.clear();vars.push_back(Var{0});epoch=tick=0;
 for(int h=0;h<2;h++)setv(id(w[h]),true);
}
extern "C" void s_walk(int steps,double sec){
 using namespace std;size_t best=miss.size();V undo;array<int,120>ord;iota(ord.begin(),ord.end(),0);
 auto st=chrono::steady_clock::now();int last=0;
 for(int i=0;i<steps&&!miss.empty();i++){
  if(!(i&31)&&chrono::duration<double>(chrono::steady_clock::now()-st).count()>sec)break;
  tick++;K r=rows[gen()%4==0?miss.back():miss[gen()%miss.size()]];Move pick;int clean=0,posi=0;
  bool noisy=i-last>60&&gen()%5==0;
  for(int j=0;j<120;j++){
   swap(ord[j],ord[j+gen()%(120-j)]);K c=tc(r,ord[j]);if(hd(c,vars[1].c)<5||hd(c,vars[2].c)<5)continue;
   Move a;a.c=c;owners(c,a,true);auto it=ids.find(c);bool tabu=it!=ids.end()&&tick-vars[it->second].last<9;
   int gain=a.hits-a.loss;a.sc=16*gain-2*a.n-55*tabu+int(gen()%(noisy?57:10));
   if(a.sc>pick.sc)pick=a;clean+=!a.n;posi+=gain>0&&!tabu;if(clean>=3||posi>=5)break;
  }
  assert(pick.c);
  for(int j=0;j<pick.n;j++){assert(pick.b[j]>2);setv(pick.b[j],false);undo.push_back(-pick.b[j]);}
  int z=id(pick.c);setv(z,true);undo.push_back(z);
  if(miss.size()<=best){if(miss.size()<best)last=i;best=miss.size();undo.clear();}
 }
 for(auto j=undo.rbegin();j!=undo.rend();++j)setv(abs(*j),*j<0);
}
extern "C" int s_holes(int*x){std::copy(miss.begin(),miss.end(),x);return miss.size();}
extern "C" int s_centers(uint64_t*x){int n=0;for(auto v:vars)if(v.on)x[n++]=v.c;return n;}
extern "C" int s_held(int z,int*x){int n=0;for(int t=0;t<120;t++){K r=tc(vars.at(z).c,t);int i=req.get(r,mix(r));if(i)x[n++]=i-1;}return n;}
extern "C" void s_options(int i,uint64_t*k,int*n,int*b){
 for(int t=0;t<120;t++){K c=k[t]=tc(rows.at(i),t);if(hd(c,vars[1].c)<5||hd(c,vars[2].c)<5){n[t]=-1;continue;}
  Move a;owners(c,a,false);n[t]=a.n;std::copy_n(a.b.begin(),a.n,b+120*t);}
}
extern "C" void s_patch(const int*z,int n,const uint64_t*c,int m){
 for(int i=0;i<n;i++){assert(z[i]>2);setv(z[i],false);}for(int i=0;i<m;i++)setv(id(c[i]),true);
}
extern "C" void s_free(const uint64_t*c,int n,int other,unsigned char*out){
 for(int i=0;i<n;i++)out[i]=rankrel(c[i],other)!=4&&freec(c[i]);
}
extern "C" int s_push(uint64_t c){if(!freec(c))return 0;int z=id(c);setv(z,true);return z;}
extern "C" void s_pop(int z){assert(z>2);setv(z,false);}
extern "C" int s_match(uint64_t b,const uint64_t*r,const int*mask,int n,int*out){
 V at;for(int i=0;i<n;i++)if(!occ.get(r[i],mix(r[i])))at.push_back(i);
 int s=at.size();Blossom g(s);
 for(int i=0;i<s;i++)for(int j=0;j<i;j++){
  int x=at[i],y=at[j];if(!(mask[x]&mask[y])&&freec(b^r[x]^r[y])){g.g[i].push_back(j);g.g[j].push_back(i);}
 }
 g.solve();std::fill_n(out,n,-2);int def=0;
 for(int i=0;i<s;i++){int j=g.mate[i];out[at[i]]=j<0?-1:at[j];def+=j<0;}
 return def;
}
'''
(work/"e.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                str(work/"e.cpp"),"-o",str(work/"e.so")],check=True)
lib=ct.CDLL(str(work/"e.so"))
U=np.uint64; Z=np.int32; ii=ct.c_int
def ptr(t):return np.ctypeslib.ndpointer(dtype=t,flags="C_CONTIGUOUS")
u,z,byte=ptr(U),ptr(Z),ptr(np.uint8)
for name,args,ret in [
    ("init",[u,ii,u,ct.c_uint],None),("walk",[ii,ct.c_double],None),
    ("holes",[z],ii),("centers",[u],ii),("held",[ii,z],ii),("options",[ii,u,z,z],None),
    ("patch",[z,ii,u,ii],None),("free",[u,ii,ii,byte],None),
    ("push",[ct.c_uint64],ii),("pop",[ii],None),
    ("match",[ct.c_uint64,u,z,ii,z],ii)]:
    f=getattr(lib,"s_"+name);f.argtypes=args;f.restype=ret

T=list(it.combinations(range(16),2))
I,J=(4*np.array(T,dtype=U)).T
def prod(C):
    a=np.asarray(C,dtype=U).reshape(-1,1);d=((a>>I)^(a>>J))&U(15)
    return a^(d<<I)^(d<<J)
def pack(q):return sum(x<<(4*i) for i,x in enumerate(q))
def change(q,cy):return sum((q[i]^q[j])<<(4*i) for i,j in zip(cy,cy[1:]+cy[:1]))
def pin(b):
    q=list(range(16))
    for cy in ([(0,1,2,3,4)] if not b else [(0,1,2,3),(4,5)]):
        for i,j in zip(cy,cy[1:]+cy[:1]):q[i]=j
    return q
tri=[cy for a,b,c in it.combinations(range(16),3) for cy in [(a,b,c),(a,c,b)]]
emsk=np.array([(1<<a)|(1<<b) for a,b in T],dtype=Z)
tmsk=np.array([sum(1<<v for v in c) for c in tri],dtype=Z)
te=np.array([[T.index(tuple(sorted(e))) for e in it.combinations(c,2)] for c in tri],dtype=Z)
pairs=np.array([(i,j) for i,j in it.combinations(range(120),2) if not (emsk[i]&emsk[j])],dtype=Z)
pm=emsk[pairs[:,0]]|emsk[pairs[:,1]]
pid=np.full((120,120),-1,dtype=Z)
for i,(e,f) in enumerate(pairs):pid[e,f]=pid[f,e]=i
fre=np.array([np.flatnonzero((emsk&m)==0) for m in tmsk],dtype=Z)
frp=np.array([np.flatnonzero((emsk&m)==0) for m in pm],dtype=Z)
partner=[np.flatnonzero((tmsk&m)==0) for m in tmsk]
third=[np.flatnonzero((tmsk&m)==0) for m in pm]
tri_with_edge=[np.flatnonzero((tmsk&m)==m) for m in emsk]
def geom(q):
    r=U(pack(q));e=np.array([change(q,ed) for ed in T],dtype=U)
    a=np.array([change(q,cy) for cy in tri],dtype=U);p=e[pairs[:,0]]^e[pairs[:,1]]
    four=np.array([int(r)^change(q,(s[0],)+tail) for s in it.combinations(range(16),4)
                   for tail in it.permutations(s[1:])],dtype=U)
    return (r,e,a,p,four,(r^a)[:,None]^e[fre],(r^p)[:,None]^e[frp])
def repair(target,rng,deadline,stats):
    act=set();rr={target};ch={};held={}
    keys=np.empty(120,dtype=U);ns=np.empty(120,Z);bl=np.empty((120,120),Z);buf=np.empty(120,Z)
    def opts(i):
        if i not in ch:
            lib.s_options(i,keys,ns,bl)
            ch[i]=[(int(keys[t]),frozenset(map(int,bl[t,:n]))) for t,n in enumerate(ns.tolist()) if n>=0]
        return ch[i]
    def own(x):
        if x not in held:
            n=lib.s_held(x,buf);held[x]=tuple(map(int,buf[:n]))
        return held[x]
    def amo(s,v):
        if len(v)==2:s.add_clause([-v[0],-v[1]])
        elif len(v)>2:s.add_atmost(v,1)
    for _ in range(18):
        if len(rr)>1700 or time.monotonic()>deadline:return False
        rows=sorted(rr);ids={};kk=[];vv=[]
        for i in rows:
            v=[]
            for c,B in opts(i):
                if B<=act:
                    if c not in ids:kk.append(c);ids[c]=len(kk)
                    v.append(ids[c])
            vv.append(v)
        core=[i for i,v in zip(rows,vv) if not v]
        if not core:
            top=len(kk);ass=list(range(top+1,top+1+len(rows)))
            with Minicard() as s:
                for a,v in zip(ass,vv):s.add_clause([-a]+v);amo(s,v)
                for _ in range(80):
                    if time.monotonic()>deadline:return False
                    s.conf_budget(3000);ans=s.solve_limited(assumptions=ass)
                    if ans is None:return False
                    if not ans:
                        core=[rows[a-top-1] for a in s.get_core()]
                        stats["restricted_cores"]+=1;break
                    cs=np.array([kk[a-1] for a in s.get_model() if 0<a<=top],dtype=U)
                    x=np.sort(prod(cs).ravel());bad=np.unique(x[:-1][x[1:]==x[:-1]])
                    if not len(bad):
                        zz=np.array(sorted(act),dtype=Z);lib.s_patch(zz,len(zz),cs,len(cs))
                        stats["repairs"]+=1;return True
                    for a in prod(bad):amo(s,[ids[int(c)] for c in a if int(c) in ids])
                    stats["collision_amos"]+=len(bad)
                else:return False
        rng.shuffle(core);old=len(act)
        for i in core[:8]:
            moves=sorted((sum(1+len(own(z)) for z in B-act)+2*rng.random(),c,B-act)
                         for c,B in opts(i) if B-act)
            for _,_,out in moves[:(8 if len(core)<=2 else 3)]:
                for z in sorted(out):
                    assert z>2
                    if z not in act:act.add(z);rr.update(own(z))
        if old==len(act):return False
    return False

def getC():
    c=np.empty(150000,dtype=U);return np.sort(c[:lib.s_centers(c)].copy())
def audit(C,gg,pins,window):
    assert set(map(int,pins))<=set(map(int,C)) and np.all(C[1:]>C[:-1])
    d=((C[:,None]>>(4*np.arange(16,dtype=U)))&U(15)).astype(np.uint8)
    assert np.all(np.sort(d,axis=1)==np.arange(16))
    par=np.zeros(len(d),dtype=bool)
    for i,j in T:par^=d[:,i]>d[:,j]
    assert not par.any()
    V=np.empty(120*len(C),dtype=U)
    for i in range(0,len(C),512):V[120*i:120*(i+len(C[i:i+512]))]=prod(C[i:i+512]).ravel()
    V.sort();assert np.all(V[1:]!=V[:-1])
    def hits(A):
        j=np.searchsorted(V,A);return (j<len(V))&(V[np.minimum(j,len(V)-1)]==A)
    facts=[];synd=[]
    for g in gg:
        f=hits(g[4]);l=hits(g[5]);p=hits(g[6])
        facts.append((int(f.sum()),int(l.all(1).sum()),int(p.all(1).sum())))
        for x in (l,p):
            synd.append(sum(1<<int(i) for i in np.flatnonzero(x.sum(1)%2)))
    return facts,synd,int(hits(window).sum()),len(V)

def candidates(group,j):
    if group==0:
        tt=partner[j];return np.full(len(tt),j,Z),tt
    # Every (3,2,2) column whose seven-bit signature touches link j:
    # either its persistent pair is j, or one edge of j comes from its triangle.
    ps=[np.full(len(third[j]),j,Z)];ts=[third[j]]
    for e,f in (pairs[j],pairs[j][::-1]):
        pp=pid[e,frp[j]]
        x=np.repeat(pp,len(tri_with_edge[f]));y=np.tile(tri_with_edge[f],len(pp))
        good=(pm[x]&tmsk[y])==0;ps.append(x[good]);ts.append(y[good])
    return np.concatenate(ps),np.concatenate(ts)

def fill_syndrome(h,kind,g,rhs,rng,deadline):
    # Independent optional columns form a globally collision-free bank. Releasing
    # the unused basis columns after back-substitution allows subsequent systems
    # to use their products. No optional column hits either shell at the other root.
    if not rhs:return (0,0,0,0)
    n=(1120,5460)[kind];basis=[None]*n;bank=[];attempts=0;rem=rhs;sol=0
    def reduce_rhs(v):
        pr=0;free=0
        while v:
            j=v.bit_length()-1
            if basis[j] is None:free|=1<<j;v^=1<<j
            else:
                x,y=basis[j];v^=x;pr^=y
        return free,pr
    def inspect(idx,tt,dual=None):
        nonlocal attempts
        r,e,a,p=g[:4]
        keys=np.ascontiguousarray(r^a[tt]^(a[idx] if kind==0 else p[idx]),dtype=U)
        ok=np.empty(len(keys),np.uint8);lib.s_free(keys,len(keys),1-h,ok)
        if kind:
            E,F=pairs[idx].T;u,v,w=te[tt].T
            sigs=np.column_stack((idx,pid[E,u],pid[E,v],pid[E,w],pid[F,u],pid[F,v],pid[F,w]))
        else:sigs=np.column_stack((idx,tt))
        num=0
        for t in np.flatnonzero(ok):
            v=sum(1<<int(i) for i in sigs[t]);attempts+=1
            if dual is not None and not ((dual&v).bit_count()&1):continue
            pr=1<<len(bank)
            while v:
                j=v.bit_length()-1
                if basis[j] is None:break
                x,y=basis[j];v^=x;pr^=y
            if not v:continue
            z=lib.s_push(int(keys[t]))
            if z:
                bank.append(z);basis[j]=(v,pr);num+=1
                if dual is not None:break
        return num
    # Random independent columns first, dual-guided targeted columns near the end.
    dull=0
    while rem and time.monotonic()<deadline and dull<2:
        if len(bank)<n*.93 and dull==0:
            idx=rng.integers(n,size=2500)
            pool=partner if not kind else third
            tt=np.array([pool[i][j] for i,j in zip(idx,rng.integers(len(pool[0]),size=len(idx)))],dtype=Z)
            gained=inspect(idx,tt)
            if gained<12:dull=1
        else:
            j=rem.bit_length()-1;y=1<<j
            for i,b in enumerate(basis):
                if b is not None and (b[0]&y).bit_count()%2:y|=1<<i
            assert (rhs&y).bit_count()%2 and all(b is None or (b[0]&y).bit_count()%2==0 for b in basis)
            supp=[i for i in range(n) if (y>>i)&1 and i!=j]
            rng.shuffle(supp);gained=0
            for k in [j]+supp:
                if time.monotonic()>=deadline:break
                ix,tt=candidates(kind,k);order=rng.permutation(len(ix))
                gained=inspect(ix[order],tt[order],y)
                if gained:break
            if not gained:dull=2
        rem,sol=reduce_rhs(rhs)
    for i,zv in enumerate(bank):
        if not (sol>>i)&1:lib.s_pop(zv)
    return len(bank),sol.bit_count(),rem.bit_count(),attempts

base=geom(list(range(16)))
small_l=tmsk<64
D={T.index(e) for e in [(0,1),(2,3),(4,5),(6,7)]}
small_p=(pm<64)|np.array([i in D and j in D for i,j in pairs])
for b in (0,1):
    branch_start=time.monotonic()
    stop=branch_start+min(134,(281-(branch_start-start))/(2-b))
    rng=np.random.default_rng(160700+b);prng=random.Random(160700+b)
    roots=[base,geom(pin(b))];pins=np.array([r[0] for r in roots],dtype=U)
    R=np.unique(np.concatenate([v.ravel() for g in roots for v in (g[4],g[5][small_l],g[6][small_p])]))
    lib.s_init(R,len(R),pins,160700+b)
    lib.s_walk(40000,18)
    buf=np.empty(len(R),Z);holes=lib.s_holes(buf);stats=Counter()
    limit=min(stop-45,branch_start+35)
    while holes and time.monotonic()<limit:
        i=prng.choice(sorted(map(int,buf[:holes])))
        repair(i,prng,min(limit,time.monotonic()+2),stats)
        holes=lib.s_holes(buf)
    C=getC();facts,rhs,hit,nprod=audit(C,roots,pins,R)
    print("base",b,hit,"/",len(R),"centers",len(C),"four/layers/links complete",facts,
          "odd residuals (layer,link at each root)",[x.bit_count() for x in rhs],dict(stats),flush=True)
    predicted=[0]*4
    for j in (0,2,1,3):
        h,kind=divmod(j,2)
        left=stop-time.monotonic()
        scale={0:.1,2:.12,1:.43,3:.76}[j]
        info=fill_syndrome(h,kind,roots[h],rhs[j],rng,time.monotonic()+max(2,left*scale))
        predicted[j]=info[2]
        print("bank",b,h,("layer","link")[kind],"rank,selected,unresolved syndrome weight,free proposals",
              info,flush=True)
    C=getC();facts,synd,hit,nprod=audit(C,roots,pins,R)
    assert [x.bit_count() for x in synd]==predicted
    print("CERTIFIED",b,hit,"/",len(R),"centers",len(C),"distinct tc",nprod,
          "complete four/layers/links",facts,"odd residuals",predicted,"sha256",
          hashlib.sha256(C.astype("<u8").tobytes()).hexdigest(),flush=True)
    np.save(work/f"b{b}.npy",C)
    # Interleave the four families so a timed census is not biased to one root.
    groups=[(h,kind,i) for h in range(2) for kind,n in enumerate((1120,5460)) for i in range(n)]
    prng.shuffle(groups);hist=[Counter() for _ in range(4)];samples={}
    maskrows=[np.ascontiguousarray(emsk[f]) for f in (fre,frp)]
    out=np.empty(78,Z)
    for itno,(h,kind,i) in enumerate(groups):
        if itno%32==0 and time.monotonic()>=stop:break
        g=roots[h];basekey=int(g[0]^(g[2] if not kind else g[3])[i]);rr=g[5+kind][i]
        d=lib.s_match(basekey,rr,maskrows[kind][i],len(rr),out)
        mates=out[:len(rr)];res=int((mates!=-2).sum())
        assert (d%2)==(res%2) and int((mates==-1).sum())==d
        for v in np.flatnonzero(mates>=0):
            assert mates[mates[v]]==v and not (maskrows[kind][i,v]&maskrows[kind][i,mates[v]])
        typ="empty" if res==0 else "perfect" if not d else "parity_only" if d==res%2 else "beyond_parity"
        j=2*h+kind;hist[j][typ]+=1
        if typ=="beyond_parity" and j not in samples:samples[j]=(i,res,d)
    print("frozen residual maximum-matching census",b,
          "(empty/perfect nonempty/parity-only failure/deficiency beyond parity)",
          [dict(v) for v in hist],"examples (group id,residual vertices,unmatched)",samples,flush=True)
```
