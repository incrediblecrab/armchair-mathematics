```python
import ctypes, hashlib, itertools as it, shutil, subprocess, tempfile, time
from collections import Counter
from fractions import Fraction
from pathlib import Path
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
d = Path(tempfile.mkdtemp(prefix="repair5-", dir=".")).resolve()
cc = shutil.which("g++") or shutil.which("clang++")
def edge(a,b): return min(a,b),max(a,b)
B = nx.icosahedral_graph()
be = sorted(edge(a,b) for a,b in B.edges())
mid = {e:i+12 for i,e in enumerate(be)}
M = nx.Graph()
for (a,b),m in mid.items(): M.add_edges_from(((a,m),(b,m)))
for a,b,c in it.combinations(range(12),3):
    if (a,b) in mid and (a,c) in mid and (b,c) in mid:
        x,y,z = mid[a,b],mid[a,c],mid[b,c]
        M.add_edges_from(((x,y),(y,z),(z,x)))
def lift(t): return tuple(t)+tuple(mid[edge(t[a],t[b])] for a,b in be)
def im(f,e): return edge(f[e[0]],f[e[1]])
r = lift((1,5,4,10,7,0,11,2,6,3,9,8))
me = sorted(edge(a,b) for a,b in M.edges())
oo = sorted({tuple(sorted((e,im(r,e),im(r,im(r,e))))) for e in me})
oid = {e:i for i,o in enumerate(oo) for e in o}
vo = sorted({tuple(sorted((u,r[u],r[r[u]]))) for u in range(42)})
vi = {v:i for i,o in enumerate(vo) for v in o}
assert len(oo)==40 and len(vo)==14

old = next((p.parent for p in Path(".").glob("repair4-*/rows")
            if (p.parent/"ok").is_file()),None)
if old is None:
    # Rebuild the effective-mask/core incidence file if separate sandbox
    # runs have separate filesystems. No use of turn 3's invalid census.
    adj = [[(v,1<<oid[edge(u,v)]) for v in M[u]] for u in range(42)]
    bad = set()
    def dfs(a,v,seen,l,m):
        for b,f in adj[v]:
            if b==a:
                if l in (2,4,6): bad.add(m|f)
            elif l<6 and b>a and not seen>>b&1:
                dfs(a,b,seen|1<<b,l+1,m|f)
    for v in range(42): dfs(v,v,1<<v,0,0)
    pats=[]
    for f in sorted(bad,key=lambda x:(x.bit_count(),x)):
        if not any((p&f)==p for p in pats): pats.append(f)
    sym=set()
    for f in nx.isomorphism.GraphMatcher(B,B).isomorphisms_iter():
        h=lift(tuple(f[i] for i in range(12)))
        z=[{oid[im(h,e)] for e in o} for o in oo]
        if all(len(x)==1 for x in z): sym.add(tuple(next(iter(x)) for x in z))
    emb=nx.check_planarity(M)[1]
    assert len(pats)==514 and len(sym)==4
    (d/"data").write_text("\n".join([" ".join(map(str,pats))]+
        [" ".join(map(str,p)) for p in sorted(sym)]+
        [" ".join(str(x) for e in o for x in e) for o in oo]+
        [" ".join(map(str,[len(M[v]),*emb.neighbors_cw_order(v)])) for v in range(42)])+"\n")
    src=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;using U=uint64_t;
const U ALL=(1ULL<<40)-1;
int pc(U x){return __builtin_popcountll(x);} int lo(U x){return __builtin_ctzll(x);}
vector<U> inc[40],pats; U lut[4][4][1024],ban;
int ep[40][3][2];vector<int> ringv[42];map<string,int> ids;
int nsol,nrep,norb,neff;
int code(U live,U*g){
 string best;int deg=43;
 for(U q=live;q;q&=q-1)deg=min(deg,pc(g[lo(q)]));
 for(U q=live;q;q&=q-1){int root=lo(q);if(pc(g[root])!=deg)continue;
  for(U z=g[root];z;z&=z-1)for(int dir:{-1,1}){
   int lab[42],qv[42],ref[42],n=1;fill(lab,lab+42,-1);
   lab[root]=0;qv[0]=root;ref[root]=lo(z);string s;
   for(int i=0;i<n;i++){int v=qv[i];auto&r=ringv[v];int m=r.size();
    int j=find(r.begin(),r.end(),ref[v])-r.begin();assert(j<m);
    s+=char(64+pc(g[v]));
    for(int h=0;h<m;h++,j=(j+dir+m)%m){int w=r[j];if(!(g[v]>>w&1))continue;
     if(lab[w]<0){lab[w]=n;qv[n++]=w;ref[w]=v;}s+=char(33+lab[w]);}}
   if(best.empty()||s<best)best=s;
  }}
 return ids.emplace(best,ids.size()+1).first->second;
}
void inspect(U s){
 ++nsol;int stab=0;
 for(int k=0;k<4;k++){U z=0;for(int j=0;j<4;j++)z|=lut[k][j][(s>>(10*j))&1023];
  if(z<s)return;stab+=(z==s);}
 assert(stab && 4%stab==0);norb+=4/stab;++nrep;
 for(U f:pats)assert((f&s)!=f);
 U g[42]={},reach[42][8];
 for(U q=s;q;q&=q-1)for(auto&e:ep[lo(q)]){g[e[0]]|=1ULL<<e[1];g[e[1]]|=1ULL<<e[0];}
 for(int u=0;u<42;u++){reach[u][0]=1ULL<<u;
  for(int l=1;l<8;l++){U z=0;for(U q=reach[u][l-1];q;q&=q-1)z|=g[lo(q)];reach[u][l]=z;}
  assert(!(reach[u][7]>>u&1));}
 int eff=0;
 for(U q=ALL^s;q;q&=q-1){auto&e=ep[lo(q)][0];U v=1ULL<<e[1];bool a=false;
  for(int l=2;l<=5;l++)if(!((reach[e[0]][l]|reach[e[0]][7-l])&v))a=true;eff+=a;}
 if(!eff)return;++neff;
 U live=(1ULL<<42)-1;bool change=true;
 while(change&&pc(live)>1){change=false;
  for(U q=live;q&&!change;q&=q-1){int u=lo(q);
   for(U z=live^(1ULL<<u);z;z&=z-1)if(!(g[u]&~g[lo(z)])){
    for(U h=g[u];h;h&=h-1)g[lo(h)]&=~(1ULL<<u);
    live^=1ULL<<u;change=true;break;}}}
 cout<<hex<<s<<dec<<" "<<eff;
 while(live){U comp=0,layer=live&-live;
  while(layer){comp|=layer;U more=0;for(U q=layer;q;q&=q-1)more|=g[lo(q)];layer=more&~comp;}
  live^=comp;if(pc(comp)>2)cout<<" "<<code(comp,g);}
 cout<<"\n";
}
void solve(U pos,U av,int need){
 if(!need){if(av)return;
  for(U q=ALL&~(pos|ban);q;q&=q-1){bool b=false;
   for(U f:inc[lo(q)])if(!(f&~pos)){b=true;break;}if(!b)return;}
  inspect(pos);return;}
 while(pc(av)>=need){U b=av&-av;av^=b;U next=av;
  for(U f:inc[lo(b)]){U z=f&~pos;if(!(z&(z-1)))next&=~z;}
  solve(pos|b,next,need-1);}
}
int main(){
 for(int i=0;i<514;i++){U f;cin>>f;pats.push_back(f);if(pc(f)==1)ban|=f;
  for(U q=f;q;q&=q-1)inc[lo(q)].push_back(f^(q&-q));}
 for(int k=0;k<4;k++){int p[40];for(int&v:p)cin>>v;
  for(int j=0;j<4;j++)for(int x=1;x<1024;x++)
   lut[k][j][x]=lut[k][j][x&(x-1)]|(1ULL<<p[10*j+lo(x)]);}
 for(auto&o:ep)for(auto&e:o)cin>>e[0]>>e[1];
 for(auto&r:ringv){int n;cin>>n;r.resize(n);for(int&v:r)cin>>v;}assert(cin);
 solve(0,ALL^ban,20);
 assert(nsol==168270&&norb==nsol&&nrep==42274&&neff==19014&&ids.size()==1633);
}
'''
    (d/"enum.cpp").write_text(src)
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(d/"enum.cpp"),"-o",str(d/"enum")],check=True)
    with (d/"data").open() as a,(d/"rows").open("w") as b:
        subprocess.run([str(d/"enum")],stdin=a,stdout=b,check=True)
    rowfile=d/"rows"
    oldok=set()
else:
    rowfile=old/"rows"
    oldok=set(map(int,(old/"ok").read_text().split()))

rows=[(int(m,16),int(e),tuple(map(int,rest)))
      for m,e,*rest in map(str.split,rowfile.read_text().splitlines())]
freq=Counter(i for m,e,ids in rows for i in ids)
assert len(rows)==19014 and len(freq)==1633
print("effective seeds, core codes, previous exclusions on disk",len(rows),len(freq),len(oldok),flush=True)

# Exact enumeration of maximal independent sets. Cache one actual
# independent-set witness for each base-4 vector of vertex-orbit counts.
# Rotations here certify ONLY the UNREPAIRED seed's ratio (<66/29);
# we impose no symmetry on a coloring of a repaired graph.
libsrc=r'''
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <vector>
using U=uint64_t;using V=uint32_t;
static U adj[42];static V digits[42];
static std::unordered_map<V,U> seen;
static std::vector<V> vec;static std::vector<U> sets;
static int lo(U x){return __builtin_ctzll(x);}
static void bk(U p,U x,U s,V a){
 if(!p){if(!x)seen.emplace(a,s);return;}
 int best=-1;U pivot=0;
 for(U q=p|x;q;q&=q-1){U t=adj[lo(q)];int n=__builtin_popcountll(t&p);
  if(n>best){best=n;pivot=t;}}
 for(U q=p&~pivot;q;q&=q-1){U b=q&-q;int v=lo(q);U n=adj[v];
  bk(p&n,x&n,s|b,a+digits[v]);p^=b;x|=b;}
}
extern "C" int run(U*g,V*dig){
 U all=(1ULL<<42)-1;
 for(int i=0;i<42;i++){adj[i]=all&~(g[i]|(1ULL<<i));digits[i]=dig[i];}
 seen.clear();vec.clear();sets.clear();bk(all,0,0,0);
 for(auto&p:seen){vec.push_back(p.first);sets.push_back(p.second);}return vec.size();
}
extern "C" V* codes(){return vec.data();}
extern "C" U* witnesses(){return sets.data();}
'''
(d/"mw.cpp").write_text(libsrc)
subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",str(d/"mw.cpp"),"-o",str(d/"mw.so")],check=True)
lib=ctypes.CDLL(str(d/"mw.so"))
U=ctypes.c_uint64; V=ctypes.c_uint32
lib.run.argtypes=[ctypes.POINTER(U),ctypes.POINTER(V)]
lib.codes.restype=ctypes.POINTER(V)
lib.witnesses.restype=ctypes.POINTER(U)
digits=(V*42)(*(1<<(2*vi[u]) for u in range(42)))
shift=np.arange(0,28,2,dtype=np.uint32)

def seed_upper(m):
    g=[0]*42
    for i,o in enumerate(oo):
        if m>>i&1:
            for a,b in o: g[a]|=1<<b;g[b]|=1<<a
    n=lib.run((U*42)(*g),digits)
    codes=np.ctypeslib.as_array(lib.codes(),shape=(n,))
    I=np.ctypeslib.as_array(lib.witnesses(),shape=(n,))
    C=((codes[:,None]>>shift)&3).astype(np.int32)
    # Try highest cardinality rows first; a strict upper certificate
    # found on a restricted column set needs no pricing check.
    size=C.sum(1)
    for bound in (2,42):
        idx=np.flatnonzero(size>=int(size.max())-bound)
        D=C[idx]
        z=linprog(np.full(len(idx),3.),A_ub=-D.T,b_ub=-np.ones(14),method="highs")
        if not z.success:
            if bound==42: raise RuntimeError(z.message)
            continue
        if bound<42 and z.fun>=66/29-1e-8: continue
        # Prefer small integer certificates. If rational reconstruction
        # is inconvenient, ceiling rounding is safe with exact rechecking.
        sel=z.x>1e-10
        x=z.x[sel]
        from math import lcm
        den=lcm(*(Fraction(float(y)).limit_denominator(10000).denominator for y in x))
        scale=den if den<100000000 else 1000000
        q=np.rint(x*scale).astype(np.int64)
        if int(q.sum())==0 or 29*3*int(q.sum())>=66*int((q@D[sel]).min()):
            if z.fun<66/29-1e-8: q=np.ceil(x*1000000).astype(np.int64)
        coverage=[0]*42;total=0
        for weight,ind in zip(q,I[idx[sel]]):
            w=int(weight);s=int(ind)
            assert w>=0
            vs=[v for v in range(42) if s>>v&1]
            assert all(not(g[v]&s) for v in vs)
            for _ in range(3):
                for v in vs: coverage[v]+=w
                total+=w;vs=[r[v] for v in vs]
        assert total==3*int(q.sum()) and min(coverage)==int((q@D[sel]).min())
        upper=Fraction(total,min(coverage))
        if upper<Fraction(66,29): return upper,None
        if bound==42:
            du=-z.ineqlin.marginals
            fr=[Fraction(float(y)).limit_denominator(10000) for y in du]
            den=lcm(*(v.denominator for v in fr))
            if den<10**9:
                w=np.array([int(y*den) for y in fr],dtype=np.int64)
                if min(w)>=0 and w.sum()>0:
                    lower=Fraction(3*int(w.sum()),int((C@w).max()))
                    return upper,(lower,list(map(int,w)))
            return upper,None
    raise AssertionError

# If the old files are not accessible, prioritize rare cores but recheck
# every core independently instead of assuming that integer IDs agree.
order=sorted(rows,key=lambda z:(min((freq[i] for i in z[2]),default=0),z[0]))
ok=set(oldok); tested=Counter(); rejected=[];certs=Counter()
for m,e,ids in order:
    if all(i in ok for i in ids): continue
    if time.monotonic()-start>266: break
    up,lower=seed_upper(m)
    tested["seeds"]+=1
    if up<Fraction(66,29):
        ok.update(ids)
        certs[up]+=1
    else:
        rejected.append((hex(m),e,ids,str(up),
                         None if lower is None else (str(lower[0]),lower[1])))
remaining=[(hex(m),e,ids) for m,e,ids in rows if any(i not in ok for i in ids)]
print("exactly excluded core codes",len(ok),"of",len(freq),"new seed solves",tested["seeds"],
      "certified upper-ratio histogram",[(str(v),n) for v,n in certs.most_common(12)],
      "largest certified strict upper",str(max(certs)) if certs else None,flush=True)
print("remaining effective seed count",len(remaining),"examples",remaining[:15],
      "solved but not strictly excluded",len(rejected),rejected[:8],
      "seconds",round(time.monotonic()-start,1),flush=True)
(d/"ok").write_text(" ".join(map(str,sorted(ok))))
```
