```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations
from math import factorial, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as C
import hashlib, shutil, subprocess, time, zlib
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

start = time.monotonic()
F = 4095
V = range(12)
profiles = [(0,p,12-p,l,h) for p in (4,5,6) for l in range(3,p)
            for h in range(12-p+l,12)]
expected = [(105,77),(357,318),(242,229),(242,228),(384,339),
            (468,448),(316,303),(468,398),(316,303),(316,257)]

# Rebuild the unmarked forests in the same canonical order as turn 3.
cat = defaultdict(set)
for n in range(1,13):
    for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        centers = nx.center(g)
        bip = nx.algorithms.bipartite.color(g)
        for flip in range(2):
            col = {v:bip[v]^flip for v in g}
            a = sum(c == 0 for c in col.values())
            if a > 6 or n-a > 8:
                continue
            def rec(u,parent):
                return col[u], tuple(sorted(rec(v,u) for v in g[u] if v != parent))
            cat[a,n-a].add(min(rec(c,None) for c in centers))

@cache
def forests(a,b,k):
    if not k:
        return ((),) if (a,b) == (0,0) else ()
    out = set()
    for (i,j),types in cat.items():
        if i<=a and j<=b and a+b-i-j>=k-1:
            for rem in forests(a-i,b-j,k-1):
                out.update((t,)+rem for t in types if not rem or t<=rem[0])
    return tuple(sorted(out))

@cache
def aut(t):
    return prod(aut(k)**m * factorial(m) for k,m in Counter(t[1]).items())

def emit(f,p,q):
    ids = [iter(range(p)),iter(range(p,p+q))]
    row = [0]*12
    def rec(t):
        c,ch = t
        u = next(ids[c])
        for tt in ch:
            v = rec(tt)
            i,j = (u,v) if c else (v,u)
            row[i] |= 1<<j
        return u
    for t in f:
        rec(t)
    st = prod(aut(t)**m * factorial(m) for t,m in Counter(f).items())
    wt,rem = divmod(factorial(p)*factorial(q),st)
    assert not rem
    return row,wt

# For every sole-heavy-crossing partition, solve the single-cut degree problem
# exactly as a lower-bounded integral circulation, including separator gates.
src = r'''
#include <algorithm>
#include <cassert>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int F=4095,N=34;
int ct(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
struct Flow{
 int head[N],lev[N],it[N],bal[N]{},to[512],cap[512],nx[512],ne=0;
 Flow(){fill(head,head+N,-1);}
 void add(int u,int v,int c){
  assert(ne+2<=512 && c>=0);
  to[ne]=v;cap[ne]=c;nx[ne]=head[u];head[u]=ne++;
  to[ne]=u;cap[ne]=0;nx[ne]=head[v];head[v]=ne++;
 }
 void bd(int u,int v,int lo,int hi){
  assert(lo<=hi);bal[u]-=lo;bal[v]+=lo;if(hi>lo)add(u,v,hi-lo);
 }
 int push(int u,int f){
  if(u==33)return f;
  for(int &e=it[u];e>=0;e=nx[e])if(cap[e]&&lev[to[e]]==lev[u]+1){
   int d=push(to[e],min(f,cap[e]));if(d){cap[e]-=d;cap[e^1]+=d;return d;}
  }return 0;
 }
 bool ok(){
  int need=0;
  for(int i=0;i<32;i++)if(bal[i]>0){add(32,i,bal[i]);need+=bal[i];}
   else if(bal[i]<0)add(i,33,-bal[i]);
  while(need){
   fill(lev,lev+N,-1);int q[N]={32},n=1;lev[32]=0;
   for(int i=0;i<n;i++)for(int e=head[q[i]];e>=0;e=nx[e])
    if(cap[e]&&lev[to[e]]<0){lev[to[e]]=1+lev[q[i]];q[n++]=to[e];}
   if(lev[33]<0)return false;copy(head,head+N,it);
   while(need){int d=push(32,need);if(!d)break;need-=d;}
  }return true;
 }
};
int p,q,l,P,Q,R,ho[12],hi_[12],fr[12],A[12],B[12],px[4096],qy[4096];
int uni[4096],dup_[4096],ma[4096],mb[4096];
vector<int> ys[4096];
unordered_map<string,bool> memo;
extern "C" void init(int pp,int qq,int ll){
 p=pp;q=qq;l=ll;P=(1<<p)-1;Q=((1<<q)-1)<<p;R=F^P^Q;memo.clear();
 for(int x=0;x<=F;x++){
  px[x]=ct(x&P);qy[x]=ct(x&Q);ys[x].clear();
  if(ct(x)<2||ct(x)>8)continue;
  int rest=F^x;
  for(int a=rest;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
   ys[x].push_back(rest^(a&-a)^(b&-b));
 }
}
bool exact(int u,int v,int x,int y){
 int S=F^x^y,ex=x^(1<<u),ey=y^(1<<v),in[12]{},out[12]{},j=0;
 for(int z=S;z;z&=z-1,++j){
  int i=ix(z);if(!(hi_[i]&ex))in[i]=28+j;if(!(ho[i]&ey))out[i]=30+j;
 }
 string key(12,' ');
 for(int i=0;i<12;i++){
  int b=1<<i,role=x&b?(i==u?1:0):y&b?(i==v?3:2):
   4+int(bool(in[i]))+2*int(bool(out[i]));
  key[i]=8*(A[i]+5*B[i])+role;
 }
 sort(key.begin(),key.begin()+p);sort(key.begin()+p,key.begin()+p+q);
 auto it=memo.find(key);if(it!=memo.end())return it->second;
 Flow f;
 for(int z=S;z;z&=z-1){
  int i=ix(z);if(in[i])f.bd(in[i],16+i,1,11);if(out[i])f.bd(4+i,out[i],1,11);
 }
 f.bd(1,0,3*p+3*q-l,3*p+3*q-l);f.bd(0,2,3*q-l,3*q-l);f.bd(3,1,3*p-l,3*p-l);
 for(int a=0;a<12;a++){
  int b=1<<a;
  if(b&P)f.bd(0,4+a,3,3);else f.bd(2,4+a,B[a],q);
  if(b&Q)f.bd(16+a,1,3,3);else f.bd(16+a,3,A[a],p);
  int allowed=fr[a]&((b&x)?F^y:F);
  for(int z=allowed;z;z&=z-1){
   int h=ix(z);f.add(out[a]&&((1<<h)&ey)?out[a]:4+a,
                      in[h]&&(b&ex)?in[h]:16+h,1);
  }
 }
 bool ans=f.ok();if(memo.size()>700000)memo.clear();memo.emplace(key,ans);return ans;
}
extern "C" int domains(int *rows,int *buf){
 memcpy(ho,rows,sizeof(ho));fill(hi_,hi_+12,0);
 int eno[12][12],h=0,mi[12]{},mo[12]{};
 for(int a=0;a<12;a++){
  fr[a]=((P&(1<<a))?F:Q)&~(1<<a);mo[a]=fr[a]|ho[a];
  for(int z=ho[a];z;z&=z-1){int v=ix(z);hi_[v]|=1<<a;eno[a][v]=h++;}
  for(int z=mo[a];z;z&=z-1)mi[ix(z)]|=1<<a;
 }
 int sa=3*p-l,sb=3*q-l;
 for(int i=0;i<12;i++){
  int b=1<<i;B[i]=(b&P)?0:max(0,4-ct(ho[i]));A[i]=(b&Q)?0:max(0,4-ct(hi_[i]));
  sa-=A[i];sb-=B[i];
 }
 if(sa<0||sb<0)return 0;
 vector<vector<int>> d(h);
 for(int z=1;z<=F;z++){
  int i=ix(z),a=z&(z-1),b=z&-z;
  uni[z]=uni[a]|ho[i];dup_[z]=dup_[a]|(uni[a]&ho[i]);
  mb[z]=max(mb[a],B[i]+int(bool(Q&b)));ma[z]=max(ma[a],A[i]+int(bool(P&b)));
 }
 for(int x=1;x<F;x++){
  int dest=uni[x]&~x;if(!dest||ct(dest)>3)continue;
  for(int y:ys[x]){
   int bh=dest&y;if(!bh||(bh&(bh-1))||(dup_[x]&bh))continue;
   if(mb[x]>q-qy[y]||ma[y]>p-px[x])continue;
   int lx=px[x]*max(0,4-p-ct(R)+ct(y&(P|R)));
   int ly=qy[y]*max(0,4-q-ct(R)+ct(x&(Q|R)));
   if(lx+ly>l)continue;
   int v=ix(bh),ut=hi_[v]&x,u=ix(ut);bool ok=true;
   for(int z=F^x^y;z;z&=z-1){
    int i=ix(z);if(!(mi[i]&(x^ut))||!(mo[i]&(y^bh))){ok=false;break;}
   }
   if(!ok)continue;
   int ax=sa,by=sb;
   for(int z=(P|R)&~y;z;z&=z-1)ax+=min(A[ix(z)],px[x]-int(bool((z&-z)&x&P)));
   for(int z=(Q|R)&~x;z;z&=z-1)by+=min(B[ix(z)],qy[y]-int(bool((z&-z)&y&Q)));
   if(max(lx,3*px[x]-ax)+max(ly,3*qy[y]-by)>l)continue;
   if(exact(u,v,x,y))d[eno[u][v]].push_back((x<<12)|y);
  }
 }
 for(const auto&v:d)if(v.empty())return 0;
 int n=0;for(const auto&v:d){buf[n++]=v.size();for(int xy:v)buf[n++]=xy;}
 assert(n<68000);return n;
}
'''
tmp = TemporaryDirectory(prefix="joint312-",dir=".")
td = Path(tmp.name).resolve()
(td/"d.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                str(td/"d.cpp"),"-o",str(td/"d.so")],check=True)
lib = C.CDLL(str(td/"d.so"))
ibuf = C.c_int*12
obuf = (C.c_int*68000)()
lib.init.argtypes = [C.c_int]*3
lib.init.restype = None
lib.domains.argtypes = [C.POINTER(C.c_int)]*2
lib.domains.restype = C.c_int

@cache
def bits(m):
    return tuple(i for i in V if m>>i&1)

deletions = [sum(1<<v for v in s) for j in (0,1,2) for s in combinations(V,j)]
assert len(deletions)==79
def reach(rows,live):
    seen = live & -live
    while True:
        t = seen
        for u in bits(seen):
            t |= rows[u]&live
        if t==seen:
            return t
        seen=t

def transpose(row):
    col=[0]*12
    for u in V:
        for v in bits(row[u]):
            col[v] |= 1<<u
    return col

def failing(row):
    col = transpose(row)
    for s in deletions:
        live=F^s
        x=reach(row,live)
        if x!=live:
            yield x,live^x
        y=reach(col,live)
        if y!=live:
            yield live^y,y

def var(a,b):
    return 1+12*a+b

class Build:
    def __init__(self,top=144,clauses=None):
        self.top=top
        self.cl=[] if clauses is None else list(clauses)
    def fresh(self):
        self.top+=1
        return self.top
    def le(self,vs,k):
        if k<0:
            self.cl.append([])
        elif k==0:
            self.cl.extend([[-v] for v in vs])
        elif k>=len(vs):
            return
        elif len(vs)<=8 or k>=len(vs)-2:
            self.cl.extend([[-v for v in c] for c in combinations(vs,k+1)])
        else:
            c=CardEnc.atmost(vs,bound=k,top_id=self.top,encoding=1)
            self.top=c.nv
            self.cl.extend(c.clauses)
    def bounds(self,vs,lo,hi):
        self.le(vs,hi)
        self.le([-v for v in vs],len(vs)-lo)

@cache
def base(p,q,l):
    b=Build()
    Q=range(p,p+q)
    for a in range(p):
        b.bounds([var(a,i) for i in V if i!=a],3,3)
    for v in Q:
        b.bounds([var(i,v) for i in V if i!=v],3,3)
    # Use two small sequential upper counters, rather than a near-n counter.
    lv=[var(a,v) for a in range(p) for v in Q]
    hi=CardEnc.equals(lv,bound=l,top_id=b.top,encoding=1)
    b.top=hi.nv
    b.cl.extend(hi.clauses)
    for S in combinations(range(p+q),2-(12-p-q)):
        b.cl.append([var(a,v) for a in range(p) for v in Q if a not in S and v not in S])
    return b.top,b.cl

@lru_cache(maxsize=190000)
def groups(p,q,xy):
    x,y=xy>>12,xy&F
    qm=((1<<q)-1)<<p
    return tuple((u,msk) for u in bits(x)
                 if (msk:=(y if u<p else y&qm)))

# Use a star with an impossible disjoint packing only to ORDER the SAT work.
# No fragment-disjointness clause or other fragment lemma enters the CNF.
def core_edges(edges,dom):
    bad=[]
    for side in (0,1):
        for v in sorted(set(e[side] for e in edges)):
            es=[j for j,e in enumerate(edges) if e[side]==v]
            if len(es)<2:
                continue
            def masks(j):
                z={xy&F if side==0 else xy>>12 for xy in dom[j]}
                out=[]
                for m in sorted(z,key=lambda i:(i.bit_count(),i)):
                    if not any((t&m)==t for t in out):
                        out.append(m)
                return out
            M={j:masks(j) for j in es}
            for k in range(2,len(es)+1):
                count=0
                for c in combinations(es,k):
                    ds=sorted((M[j] for j in c),key=len)
                    def pack(i,used):
                        return i==len(ds) or any(pack(i+1,used|a) for a in ds[i] if not a&used)
                    if not pack(0,0):
                        bad.append((sum(len(dom[j]) for j in c),c))
                        count+=1
                if count:
                    break
    return min(bad)[1] if bad else tuple(range(len(edges)))

def check_candidate(row):
    col=transpose(row)
    pairs=[(col[i].bit_count(),row[i].bit_count()) for i in V]
    assert (3,3) not in pairs and not list(failing(row))
    print("CANDIDATE row_masks",row,"(in,out)",pairs,flush=True)
    for s in deletions:
        live=F^s
        print("strong",bits(s),reach(row,live),reach(col,live),live)
    for u in V:
        for v in bits(row[u]):
            rr=row.copy()
            rr[u]^=1<<v
            got=None
            for s in deletions:
                if s.bit_count()!=2 or s&((1<<v)|(1<<u)):
                    continue
                x=1<<u
                while True:
                    z=x
                    for a in bits(x):
                        z |= rr[a]&(F^s)
                    if z==x:
                        break
                    x=z
                if not x>>v&1:
                    y=F^s^x
                    assert [(a,b) for a in bits(x) for b in bits(y&row[a])]==[(u,v)]
                    got=(x,s,y)
                    break
            assert got is not None
            print("arc/cut_masks",u,v,*got)
    print("END CANDIDATE",flush=True)

def joint(p,q,l,row,edges,dom):
    top,baseclauses=base(p,q,l)
    b=Build(top,baseclauses)
    col=transpose(row)
    Q=range(p,p+q)
    H=[v for v in V if v not in Q]
    amin={v:max(0,4-col[v].bit_count()) for v in H}
    bmin={u:max(0,4-row[u].bit_count()) for u in range(p,12)}
    sa,sb=3*p-l-sum(amin.values()),3*q-l-sum(bmin.values())
    assert min(sa,sb)>=0
    for v,lo in amin.items():
        b.bounds([var(u,v) for u in range(p) if u!=v],lo,lo+sa)
    for u,lo in bmin.items():
        b.bounds([var(u,v) for v in Q if u!=v],lo,lo+sb)
    gs={}
    def add_domains(es):
        for j in es:
            choices=[]
            for g in sorted({groups(p,q,xy) for xy in dom[j]}):
                sel=b.fresh()
                choices.append(sel)
                for u,m in g:
                    if m&(m-1)==0:
                        lit=-var(u,bits(m)[0])
                    else:
                        k=(u,m)
                        if k not in gs:
                            gs[k]=b.fresh()
                            for v in bits(m):
                                b.cl.append([-gs[k],-var(u,v)])
                        lit=gs[k]
                    b.cl.append([-sel,lit])
            b.cl.append(choices)
    core=core_edges(edges,dom)
    add_domains(core)
    rest=sorted(set(range(len(edges)))-set(core))
    lazy=set()
    with Glucose4(bootstrap_with=b.cl,with_proof=True) as sol:
        while sol.solve():
            t=len(b.cl)
            on=set(x for x in sol.get_model() if 1<=x<=144)
            adj=row.copy()
            for u in V:
                for v in V:
                    if u!=v and (u<p or v in Q) and var(u,v) in on:
                        adj[u] |= 1<<v
            for x,y in set(failing(adj)):
                cl=tuple(var(a,v) for a in bits(x) for v in bits(y) if a<p or v in Q)
                assert not any(row[a]&y for a in bits(x))
                if cl not in lazy:
                    lazy.add(cl)
                    b.cl.append(list(cl))
            if rest:
                add_domains(rest)
                rest=[]
            if len(b.cl)==t:
                check_candidate(adj)
                raise SystemExit
            sol.append_formula(b.cl[t:])
        proof=sol.get_proof() or []
    # Check every learned addition by unit propagation on the final input CNF.
    # Ignoring deletions is sound for RUP. Explicitly require the final empty clause.
    nsteps=0
    with Minisat22(bootstrap_with=b.cl) as ver:
        for line in [*proof,"0"]:
            if line.startswith("d"):
                continue
            ints=list(map(int,line.split()))
            assert ints[-1]==0
            c=ints[:-1]
            ok,_=ver.propagate(assumptions=[-i for i in c])
            assert not ok,("non-RUP",line)
            ver.add_clause(c)
            nsteps+=1
    digest=hashlib.sha256(("\n".join(proof)+"\n0\n").encode()).digest()
    return len(core),len(lazy),nsteps,digest

manifest=hashlib.sha256()
for prof,(want_n,want_keep) in zip(profiles,expected):
    r,p,q,l,h=prof
    lib.init(p,q,l)
    fs=forests(p,q,12-h)
    assert len(fs)==want_n
    cnt=Counter()
    covered_weight=0
    ts=time.monotonic()
    for index,f in enumerate(fs):
        if time.monotonic()-start>258:
            print("BUDGET boundary",prof,"next_index",index,"of",len(fs),
                  "counts",dict(cnt),"manifest",manifest.hexdigest(),flush=True)
            raise SystemExit
        row,wt=emit(f,p,q)
        n=lib.domains(ibuf(*row),obuf)
        covered_weight+=wt
        if not n:
            cnt["empty"]+=1
            manifest.update(b"E")
            continue
        edges=[(u,v) for u in V for v in bits(row[u])]
        dom=[]
        t=0
        while t<n:
            m=obuf[t]
            dom.append(obuf[t+1:t+1+m])
            t+=m+1
        assert t==n and len(dom)==len(edges)==h
        k,lc,steps,digest=joint(p,q,l,row,edges,dom)
        cnt["checked_UNSAT"]+=1
        cnt["lazy_cuts"]+=lc
        cnt["RUP_additions_including_empty"]+=steps
        cnt["star_first"]+=int(k<h)
        manifest.update(b"U"+digest)
        if (index+1)%100==0:
            print("progress",prof,index+1,"sec",round(time.monotonic()-ts,1),flush=True)
    assert cnt["checked_UNSAT"]==want_keep and cnt["empty"]==want_n-want_keep
    print("COMPLETE",prof,"labeled",covered_weight,dict(cnt),"sec",round(time.monotonic()-ts,2),
          "cumulative_manifest",manifest.hexdigest(),flush=True)
print("All ten r=0 profiles finished.",flush=True)
```
