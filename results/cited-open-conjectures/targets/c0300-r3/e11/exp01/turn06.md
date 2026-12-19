```python
import itertools as it
import math, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Only one of the minimal discrete hull orbits lacked a vertex of its
# representative's continuous polytope: E=(3/2,3/2,3/2,0), in units of 1/8.
# Check E exactly wherever no other minimal representative certifies inclusion.
start=time.monotonic()
def canon(a):
    def visit(P):
        while True:
            ms=[sum(1<<v for v in c) for c in P]
            Q=[]
            for c in P:
                g=defaultdict(list)
                for v in c:
                    g[tuple((a[v]&m).bit_count() for m in ms)].append(v)
                Q.extend(g[k] for k in sorted(g))
            if len(Q)==len(P): break
            P=Q
        cell=min(((len(c),i) for i,c in enumerate(P) if len(c)>1),default=None)
        if cell is None:
            o=[c[0] for c in P]
            return tuple(sum(((a[v]>>w)&1)<<i for i,w in enumerate(o)) for v in o)
        i=cell[1]; c=P[i]; done=[]; keys=[]
        for v in c:
            if any(not ((a[v]^a[w])&~((1<<v)|(1<<w))) for w in done): continue
            done.append(v)
            keys.append(visit(P[:i]+[[v],[w for w in c if w!=v]]+P[i+1:]))
        return min(keys)
    return visit([[i for i,b in enumerate(a) if b.bit_count()==d]
                  for d in sorted({b.bit_count() for b in a})])

def hosts(n):
    if n==1:
        yield (0,)
        return
    level={canon(tuple(sum(1<<j for j in T[i]) for i in range(n)))
           for T in nx.nonisomorphic_trees(n) if max(dict(T.degree()).values())<=3}
    while level:
        nxt=set()
        for a in sorted(level):
            yield a
            for i,j in it.combinations((v for v,b in enumerate(a) if b.bit_count()<3),2):
                if a[i]&(1<<j) or a[i]&a[j]: continue
                b=list(a); b[i]|=1<<j; b[j]|=1<<i
                nxt.add(canon(b))
        level=nxt

catalog=[]
for n in range(1,12):
    for a in hosts(n):
        leaves={i for i,b in enumerate(a) if b.bit_count()<=1}
        spare=[i for i,b in enumerate(a) if b.bit_count()<3]
        if len(leaves)>3: continue
        ts=[t for t in it.combinations_with_replacement(spare,3) if leaves.issubset(t)
            and all(a[v].bit_count()+t.count(v)<=3 for v in set(t))]
        if not ts: continue
        G=nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from((i,j) for i in range(n) for j in range(i) if a[i]>>j&1)
        ok,emb=nx.check_planarity(G)
        if not ok: continue
        seen=set()
        faces=[set(emb.traverse_face(i,j,seen)) for i in G for j in G[i] if (i,j) not in seen]
        table={}
        for t in ts:
            s=frozenset(t)
            if s not in table:
                if len(s)==1 or any(s<=f for f in faces): table[s]=True
                else:
                    G.add_edges_from((n,i) for i in s)
                    table[s]=nx.check_planarity(G)[0]
                    G.remove_node(n)
        kept=[t for t in ts if table[frozenset(t)]]
        if kept: catalog.append((a,kept))
assert (len(catalog),sum(len(ts) for a,ts in catalog))==(2384,20265)

M=[x for x in range(256) if x.bit_count()==3]
def coord(t):
    x,y,z=t
    return ((x&y).bit_count(),(x&z).bit_count(),(y&z).bit_count(),(x&y&z).bit_count())
R={}
for y,z in it.product(M,repeat=2):
    t=(7,y,z); R.setdefault(coord(t),t)
points=sorted(R)
perms=list(it.permutations(range(3)))
trans=[[points.index(coord(tuple(R[p][j] for j in g))) for p in points] for g in perms]
def orbit(b):
    return {sum(1<<j for i,j in enumerate(rr) if b>>i&1) for rr in trans}
ordinary=set.union(*(orbit(b) for b in [3,176,6848503856,223207440384,4,141734051840,137438953472]))
exceptional=orbit(16985522176)
assert len(ordinary|exceptional)==25 and not ordinary&exceptional

src=r'''
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
using U=uint64_t;
struct Triple{int x[3];};
U ok[56],F=(U(1)<<56)-1,L[7][256];
int n,a[12];
U compat(U u){U r=0;for(int i=0;u;i++,u>>=8)r|=L[i][u&255];return r;}
bool search(U*d,int queue){
  while(queue){
    int i=__builtin_ctz(queue);queue&=queue-1;U allowed=compat(d[i]);
    for(int s=a[i];s;s&=s-1){
      int j=__builtin_ctz(s);U z=d[j]&allowed;if(!z)return false;
      if(z!=d[j]){d[j]=z;queue|=1<<j;}
    }
  }
  int best=-1,k=57;
  for(int i=0;i<n;i++){int l=__builtin_popcountll(d[i]);if(l>1&&l<k){k=l;best=i;}}
  if(best<0)return true;
  for(U s=d[best];s;s&=s-1){
    U e[12];std::copy(d,d+n,e);e[best]=s&-s;if(search(e,1<<best))return true;
  }return false;
}
int main(){
  int m[56];for(int&i:m)if(scanf("%d",&i)!=1)return 1;
  for(int i=0;i<56;i++)for(int j=0;j<56;j++)if(!(m[i]&m[j]))ok[i]|=U(1)<<j;
  for(int i=0;i<7;i++)for(int j=1;j<256;j++)L[i][j]=L[i][j&(j-1)]|ok[8*i+__builtin_ctz(j)];
  int N;if(scanf("%d",&N)!=1)return 1;std::vector<Triple> r(N);
  for(auto&t:r)for(int&x:t.x)if(scanf("%d",&x)!=1)return 1;
  int nt;while(scanf("%d%d",&n,&nt)==2){
    for(int i=0;i<n;i++)if(scanf("%d",a+i)!=1)return 1;
    for(int z=0;z<nt;z++){
      Triple t;for(int&x:t.x)if(scanf("%d",&x)!=1)return 1;
      U bits=0;for(int h=0;h<N;h++){
        U d[12];std::fill(d,d+n,F);int queue=0;bool valid=true;
        for(int j=0;j<3;j++){int i=t.x[j];queue|=1<<i;d[i]&=U(1)<<r[h].x[j];if(!d[i])valid=false;}
        if(valid&&search(d,queue))bits|=U(1)<<h;
      }printf("%llu\n",(unsigned long long)bits);
    }
  }
}
'''
rows=[" ".join(map(str,M)),str(len(points))]
rows+=[" ".join(str(M.index(y)) for y in R[x]) for x in points]
for a,ts in catalog:
    rows.extend([f"{len(a)} {len(ts)}"," ".join(map(str,a))])
    rows.extend(" ".join(map(str,t)) for t in ts)
with tempfile.TemporaryDirectory(dir=".") as d:
    exe=str((Path(d)/"search").resolve())
    cc=shutil.which("c++") or shutil.which("g++")
    subprocess.run([cc,"-x","c++","-O3","-std=c++17","-","-o",exe],input=src.encode(),check=True)
    raw=list(map(int,subprocess.run([exe],input=("\n".join(rows)+"\n").encode(),
                  stdout=subprocess.PIPE,check=True,timeout=160).stdout.split()))
assert len(raw)==20265
print("regenerated discrete laws, exceptional orbit", sorted(exceptional),flush=True)

mreps={3: (0,1,2),176:(0,1,2),6848503856:(0,1,2),223207440384:(0,1,2),
       4:(0,1,1),141734051840:(0,1,1),137438953472:(0,0,0)}
def pat(t): return (t[0]==t[1],t[0]==t[2],t[1]==t[2])
by_pat=defaultdict(set)
for u,t in mreps.items():
    for g,rr in zip(perms,trans):
        b=sum(1<<j for i,j in enumerate(rr) if u>>i&1)
        by_pat[pat(tuple(t[i] for i in g))].add(b)

@lru_cache(maxsize=1)
def independent(a):
    return [s for s in range(1<<len(a)) if all(not (s>>i&1 and s&b) for i,b in enumerate(a))]
def check_E(a,t):
    # All masses are in sixteenths. Exact primal/dual checks for a phase-I
    # minimization over local independent sets; the minimum is zero iff E fits.
    n=len(a); rest=sorted(set(range(n))-set(t))
    traces=[0,3,5,6]
    cols=[]
    for s in independent(a):
        u=sum((s>>v&1)<<j for j,v in enumerate(t))
        if u in traces:
            cols.append([int(u==j) for j in traces]+[s>>v&1 for v in rest])
    m=len(cols); k=len(rest); h=4+k
    cols.extend([[0]*4+[int(i==j) for i in range(k)] for j in range(k)])
    A=np.array(cols,dtype=int).T
    rhs=np.array([7,3,3,3]+[6]*k,dtype=int)
    c=np.array([0]*m+[1]*k,dtype=int)
    res=linprog(c,A_eq=A,b_eq=rhs,method="highs-ds")
    assert res.success,res.message
    def ints(v):
        q=[Fraction(float(x)).limit_denominator(10**6) for x in v]
        d=math.lcm(*(x.denominator for x in q))
        return d,np.array([int(x*d) for x in q],dtype=object)
    d,x=ints(res.x)
    assert min(x)>=0 and all(A@x==rhs*d)
    f=Fraction(int(c@x),d)
    if f:
        e,y=ints(res.eqlin.marginals)
        assert all(y@A<=e*c) and f==Fraction(int(y@rhs),e)
    return f

stats=Counter(); fails=defaultdict(list); labeled=Counter()
k=0
for a,ts in catalog:
    for t in ts:
        b=raw[k];k+=1
        if any((v&b)==v for v in by_pat[pat(t)]):
            status="certified by ordinary rep"
        else:
            assert any((v&b)==v for v in exceptional) and len(set(t))==3
            f=check_E(a,t)
            if f:
                status="missing E"
                fails[min(orbit(b))].append((a,t,b,str(f)))
            else: status="certified using E"
        stats[status]+=1
        labeled[status]+=len(set(it.permutations(t)))
print("continuous dominance on unordered marked pieces:",dict(stats))
print("slot-labeled counts on canonical hosts, not dividing by automorphisms:",dict(labeled))
for k,vs in sorted(fails.items()):
    print("uncertified discrete orbit",k,"count",len(vs),"first",vs[0],flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
