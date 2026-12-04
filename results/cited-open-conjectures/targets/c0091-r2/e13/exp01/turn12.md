```python
# Exhaust balanced five-edge cuts with distinct ports on both shores.
# Unlike turn 10, allow adjacent ports, internal bridges and loops in
# the suppressed kernel. Count joins as marked constructions, not graphs.
from collections import Counter
from functools import cache
from itertools import permutations, combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx
from pysat.solvers import Solver
from itertools import combinations

def kernels():
    # A spanning tree accounts for 14 of the 24 incidences of the eight
    # cubic kernel vertices. Pair the remaining ten, allowing loops.
    raw=set()
    for T in nx.nonisomorphic_trees(8):
        if max(dict(T.degree()).values())>3:continue
        tree=tuple(sorted(tuple(sorted(e)) for e in T.edges))
        stubs=tuple(v for v in range(8) for _ in range(3-T.degree(v)))
        def pair(s,es):
            if not s:
                raw.add(tuple(sorted(tree+es)));return
            for j in range(1,len(s)):
                if j>1 and s[j]==s[j-1]:continue
                pair(s[1:j]+s[j+1:],es+((s[0],s[j]),))
        pair(stubs,())
    bins={}
    for E in sorted(raw):
        G=nx.Graph()
        for (u,v),m in Counter(E).items():G.add_edge(u,v,m=m)
        key=(sum(u==v for u,v in E),tuple(sorted(Counter(E).values())),
             tuple(sorted(nx.triangles(G).values())))
        b=bins.setdefault(key,[])
        def gm(H):
            return nx.isomorphism.GraphMatcher(G,H,edge_match=lambda a,b:a["m"]==b["m"])
        if any(gm(H).is_isomorphic() for H in b):continue
        b.append(G);yield E,list(gm(G).isomorphisms_iter())

def shores():
    hist=Counter()
    for E,aut in kernels():
        groups=tuple(sorted(set(E)))
        H=nx.MultiGraph();H.add_edges_from(E)
        hist[bool(list(nx.bridges(H)))]+=1
        inds=[[i for i,e in enumerate(E) if e==g] for g in groups]
        acts={tuple(groups.index(tuple(sorted((p[u],p[v])))) for u,v in groups)
              for p in aut}
        seen=set()
        for extra in combinations_with_replacement(range(12),5):
            d=[0]*12
            for i in extra:d[i]+=1
            shape=tuple(tuple(d[i] for i in ix) for ix in inds)
            if any(tuple(sorted(z))!=z or z.count(0)>1 or (u==v and min(z)<2)
                   for z,(u,v) in zip(shape,groups)):continue
            if shape in seen:continue
            seen.update(tuple(shape[i] for i in p) for p in acts)
            A=[[] for _ in range(13)];w=8
            for i,(u,v) in enumerate(E):
                for _ in range(d[i]):
                    A[u].append(w);A[w].append(u);u=w;w+=1
                A[u].append(v);A[v].append(u)
            assert w==13 and all(len(set(ns))==len(ns)==(3 if i<8 else 2)
                                 and i not in ns for i,ns in enumerate(A))
            yield A
    print("suppressed kernel isotypes by has-bridge:",dict(hist),flush=True)

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
int A[13][3],c[13],ord[8],seen[8],Q[5][4],cur;
bool row(int v){
 int m=0,k=0;for(int u:A[v])if(c[u]>=0){m|=1<<c[u];k++;}
 int n=__builtin_popcount((unsigned)m);return n<=2&&(k<3||n==2);
}
void visit(int at){
 if(cur==65535)return;
 if(at==8){
  int w=65535;
  for(int j=0;j<5;j++){
   int u=8+j,a=c[A[u][0]],b=c[A[u][1]],h=0;
   for(int t=0;t<2;t++)if(a==b ? a!=t+2 : (a==t+2||b==t+2))h|=1<<t;
   w&=Q[j][h];
  }
  cur|=w;return;
 }
 int v=ord[at],avail=15;
 for(int u:A[v])if(c[u]>=0)avail&=~(1<<c[u]);
 for(;avail;avail&=avail-1){
  c[v]=__builtin_ctz((unsigned)avail);
  bool ok=true;for(int u:A[v])if(u<8&&!row(u))ok=false;
  if(ok)visit(at+1);
 }
 c[v]=-1;
}
int main(){
 for(int j=0;j<5;j++)for(int h=0;h<4;h++)for(int t=0;t<16;t++)
  if(h>>(j?((t>>(j-1))&1):0)&1)Q[j][h]|=1<<t;
 int n;assert(scanf("%d",&n)==1);
 for(int z=0;z<n;z++){
  for(int i=0;i<13;i++)for(int j=0;j<(i<8?3:2);j++)assert(scanf("%d",&A[i][j])==1);
  fill(seen,seen+8,0);
  for(int i=0;i<8;i++){
   int best=-1,bv=-1;
   for(int u=0;u<8;u++)if(!seen[u]){
    int s=0;for(int v:A[u])s+=v>=8||seen[v];
    if(s>best)best=s,bv=u;
   }
   ord[i]=bv;seen[bv]=1;
  }
  fill(c,c+8,-1);
  for(int i=0;i<16;i++){
   c[8]=0;for(int t=1;t<5;t++)c[8+t]=(i>>(t-1))&1;
   bool ok=true;for(int t=8;t<13;t++)for(int j=0;j<2;j++)
    if(A[t][j]>=8&&c[t]==c[A[t][j]])ok=false;
   for(int u=0;u<8;u++)if(!row(u))ok=false;
   cur=0;if(ok)visit(0);
   printf("%04x",cur);
  }
  puts("");
 }
}'''
As=list(shores())
print("all simple connected five-distinct-port shores of order 13:",len(As),flush=True)
with TemporaryDirectory() as td:
    f=Path(td)/"rel.cpp";f.write_text(src);exe=td+"/rel"
    subprocess.run(["g++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    data=str(len(As))+"\n"+"\n".join(" ".join(str(v) for ns in A for v in ns) for A in As)
    out=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=155)
ms=[sum(int(s[i:i+4],16)<<(4*i) for i in range(0,64,4)) for s in out.stdout.splitlines()]
assert len(ms)==len(As)

# A shore that fails even unrestrictedly with free exterior neighbours
# makes every join impossible. Exact equivalence SAT suffices; a port's
# freely chosen missing neighbour always extends its two internal colours.
def unf(A):
    e={p:i+1 for i,p in enumerate(combinations(range(13),2))}
    def x(u,v):return e[tuple(sorted((u,v)))]
    cs=[[-x(u,v)] for u,ns in enumerate(A) for v in ns if u<v]
    for a,b,c in combinations(range(13),3):
        p,q,r=x(a,b),x(a,c),x(b,c)
        cs.extend([[-p,-q,r],[-p,-r,q],[-q,-r,p]])
    for ns in A[:8]:
        a,b,c=ns;z=[x(a,b),x(b,c),x(c,a)]
        cs.append(z);cs.extend([[-u,-v] for u,v in combinations(z,2)])
    with Solver(name="g4",bootstrap_with=cs) as S:return not S.solve()
empty=sum(unf(A) for A,m in zip(As,ms) if not m)
print("zero disjoint-binary signature; of these unrestrictedly impossible:",
      ms.count(0),empty,flush=True)

# Exact compatibility count for every ordered pair and all 120 bijections.
# Invert the incidence relation: for each labelled seam state keep a bit
# for each shore accepting it. OR of these columns counts compatible shores.
def binary_orbits():
    fs=[]
    for p in permutations(range(5)):
        f=[]
        for i in range(16):
            w=(0,)+tuple((i>>j)&1 for j in range(4))
            f.append(sum((w[k]^w[p[0]])<<j for j,k in enumerate(p[1:])))
        fs.append(f)
    return fs
fs=binary_orbits()
@cache
def remap(f,row):
    ans=0
    while row:
        b=row&-row;row^=b;ans|=1<<fs[f][b.bit_length()-1]
    return ans
def act(m,j):
    f=fs[j]
    return sum(remap(j,(m>>(16*i))&65535)<<(16*f[i]) for i in range(16))
def transpose(m):
    t=0
    while m:
        b=m&-m;m^=b;i,j=divmod(b.bit_length()-1,16);t|=1<<(16*j+i)
    return t

cols=[bytearray((len(ms)+7)//8) for _ in range(256)]
for i,m in enumerate(ms):
    while m:
        b=m&-m;m^=b;cols[b.bit_length()-1][i//8]|=1<<(i%8)
cols=[int.from_bytes(b,"little") for b in cols]
tabs=[]
for t in range(32):
    v=[0]
    for j in range(8):v+=[q|cols[8*t+j] for q in v]
    tabs.append(v)
def matches(m):
    r=0
    for t,b in enumerate(m.to_bytes(32,"little")):r|=tabs[t][b]
    return r.bit_count()

pending=Counter(ms);passed=0;orbcount=0
while pending:
    m=next(iter(pending))
    # Counting all port orders makes the number of partners independent
    # of the ordering of this shore. Combine just these multiplicities.
    orb={act(m,j) for j in range(120)}
    weight=sum(pending.pop(q,0) for q in orb)
    t=transpose(m);rs={act(t,j) for j in range(120)}
    assert len(rs)==len(orb) and 120%len(rs)==0
    passed+=weight*(120//len(rs))*sum(matches(r) for r in rs)
    orbcount+=1
total=120*len(ms)**2
impossible=120*(len(ms)**2-(len(ms)-empty)**2)
assert passed+impossible<=total
print("distinct oriented binary signatures; signature orbits:",len(set(ms)),orbcount)
print("ordered shore-isotype/bijection choices: total / certified four / "
      "certified unrestrictedly impossible / unresolved:",
      total,passed,impossible,total-passed-impossible,flush=True)
```
