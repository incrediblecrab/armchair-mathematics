```python
import itertools as it, time, ctypes as ct, subprocess, tempfile, shutil, random
from pathlib import Path
from collections import defaultdict, Counter
import networkx as nx
from pysat.solvers import Solver

# A single verified terminal coloring also prices every profile that can
# reuse it after independently recoloring several nonadjacent terminals.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
inc=[[i for i,e in enumerate(E) if v in e] for v in range(12)]
tri=[m for m in range(128) if m.bit_count()==3]
free_sets=[a for a in it.combinations(range(12),3) if not any(G.has_edge(u,v) for u,v in it.combinations(a,2))]
cycles=set()
def visit(P):
    for w in G[P[-1]]:
        if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
        Q=P+[w]
        if len(Q)>=3 and G.has_edge(w,Q[0]):
            cycles.add(tuple(sorted(ix[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
        elif len(Q)<7: visit(Q)
for v in G: visit([v])
pats=set()
for I in cycles:
    for n in (3,5,7):
        for cuts in it.combinations(range(1,n),len(I)-1):
            lens=[v-u for u,v in zip((0,)+cuts,cuts+(n,))]
            a=[{1:4,2:1,3:3,4:2,5:2}[t] for t in lens]
            pats.add((sum(1<<i for i in I),sum(1<<i for i,l in zip(I,a) if l==4),
                      tuple(3*i+l for i,l in zip(I,a) if l!=4)))

src=r'''
#include <cstdint>
#include <algorithm>
#include <array>
using namespace std;
using U=uint64_t;
int V[35],nr[12][5],er[12][5],P[30],out[12],nodes,limit;
U adj[5][35];
uint32_t seed;
uint32_t rnd(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
int dfs(array<U,12> d,int done){
 if(++nodes>limit)return 0;
 if(done==4095){for(int j=0;j<12;j++)out[j]=V[__builtin_ctzll(d[j])];return 1;}
 int best=99,v=-1;
 for(int j=0;j<12;j++)if(!(done>>j&1)){
   int k=__builtin_popcountll(d[j]);if(k<best){best=k;v=j;}
 }
 U opts=d[v];
 while(opts){
   int at=rnd()%__builtin_popcountll(opts);U z=opts;while(at--)z&=z-1;
   int t=__builtin_ctzll(z);opts^=U(1)<<t;
   auto h=d;h[v]=U(1)<<t;bool ok=true;
   for(int i=0;i<5;i++){int u=nr[v][i];h[u]&=adj[P[er[v][i]]][t];if(!h[u]){ok=false;break;}}
   if(ok&&dfs(h,done|(1<<v)))return 1;
   if(nodes>limit)return 0;
 }
 return 0;
}
extern "C" void init(int*ed){
 for(int m=0,t=0;m<128;m++)if(__builtin_popcount((unsigned)m)==3)V[t++]=m;
 int deg[12]={};
 for(int i=0;i<30;i++){int u=ed[2*i],v=ed[2*i+1];
  nr[u][deg[u]]=v;er[u][deg[u]++]=i;nr[v][deg[v]]=u;er[v][deg[v]++]=i;}
}
extern "C" int color(int*p,int*ans,int lim,unsigned sd,int broad){
 seed=sd|1;limit=lim;nodes=0;copy(p,p+30,P);
 for(int l=1;l<=4;l++)for(int a=0;a<35;a++){
   U mask=0;
   for(int b=0;b<35;b++){int r=__builtin_popcount((unsigned)(V[a]&V[b]));
     if(3-l<=r&&r<=4-l&&(!broad||l==4||(r==1||r==2)))mask|=U(1)<<b;
   }adj[l][a]=mask;
 }
 array<U,12>d;d.fill((U(1)<<35)-1);
 for(int u=0;u<12;u++){bool ok=false;
   for(int j=0;j<5;j++)if(P[er[u][j]]==4){
    d[u]=1;for(int t=0;t<35;t++)if(V[t]==56)d[nr[u][j]]=U(1)<<t;ok=true;break;
   }
   if(ok)break;
 }
 if(!dfs(d,0))return 0;
 copy(out,out+12,ans);return 1;
}
'''
def run(s,lib,seconds=30):
    J=[i for i in range(30) if not s>>i&1]
    assert len(J)==24
    cl=[]; why=defaultdict(set)
    for i in J:
        t=[3*i+l for l in (1,2,3)]
        cl.append(t);cl.extend([-a,-b] for a,b in it.combinations(t,2))
    for cm,f,t in sorted(pats):
        if cm&s&~f: continue
        x=f&~s
        if not x: cl.append([-a for a in t])
        elif x.bit_count()==1: why[x.bit_length()-1].add(t)
    z=90
    for i in J:
        if () in why[i]: continue
        block=[-(3*i+3)]
        for t in sorted(why[i]):
            z+=1
            cl.extend([-z,a] for a in t)
            block.append(z)
        cl.append(block)
    # For each closed ternary label interval express membership failure with
    # just one literal (the three label indicators are exactly-one).
    def reject(i,r):
        return (-(3*i+3),3*i+1,3*i+3,-(3*i+1))[r]
    rng=random.Random(710995+s)
    stars={}; t0=time.monotonic(); steps=0
    dims=Counter(); bad=None
    with Solver(name="g4",bootstrap_with=cl) as sol:
        while time.monotonic()-t0<seconds:
            if not sol.solve():
                return ("ALL threshold-priced",steps,len(stars),dict(dims),round(time.monotonic()-t0,2))
            model=set(sol.get_model())
            p=[4 if s>>i&1 else next(l for l in (1,2,3) if 3*i+l in model) for i in range(30)]
            c=(ct.c_int*12)()
            P=(ct.c_int*30)(*p)
            if not any(lib.color(P,c,limit,rng.getrandbits(31),broad)
                       for limit,broad in ((400,1),(1200,0),(50000,0),(500000,0))):
                bad=''.join(map(str,p)); break
            col=list(c)
            ov=[(col[u]&col[v]).bit_count() for u,v in E]
            assert all(3-l<=r<=4-l for l,r in zip(p,ov))
            steps+=1
            # Aim to free a maximum-weight independent triple of terminals:
            # disjoint unit edges were already constrained in all profiles.
            rating=[sum(1+(ov[i] in (0,3)) for i in inc[v] if p[i]!=4)
                    +rng.random()*2 for v in G.nodes()]
            ranked=sorted(free_sets,key=lambda f:-sum(rating[v] for v in f))
            for free in (ranked[0],ranked[4]):
                mask=sum(1<<v for v in free)
                cut=[reject(i,ov[i]) for i,(u,v) in enumerate(E) if p[i]!=4 and not (mask&((1<<u)|(1<<v)))]
                for v in free:
                    options=set()
                    for t in tri:
                        rej=[]; ok=True
                        for i in inc[v]:
                            a,b=E[i]; r=(col[a^b^v]&t).bit_count()
                            if p[i]==4:
                                if r: ok=False; break
                            else: rej.append(reject(i,r))
                        if ok: options.add(tuple(sorted(rej)))
                    assert options
                    # All compatible choices of this star have been listed,
                    # so selecting y really rules out every extension there.
                    if () in options: continue
                    key=tuple(sorted(options))
                    if key not in stars:
                        z+=1;stars[key]=z
                        for term in key: sol.add_clause([-z,*term])
                    cut.append(stars[key])
                sol.add_clause(cut)
            dims[sum(r in (0,3) and l!=4 for r,l in zip(ov,p))]+=1
    return ("time limit" if bad is None else "needs rational pricing",steps,len(stars),dict(dims),round(time.monotonic()-t0,2),bad)

with tempfile.TemporaryDirectory(prefix="triple_price_") as d:
    path=Path(d)
    (path/"c.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-shared","-fPIC","-O3",str(path/"c.cpp"),"-o",str(path/"c.so")],check=True)
    lib=ct.CDLL(str(path/"c.so"));lib.init((ct.c_int*60)(*(v for e in E for v in e)))
    for s in (9802,1862,1866,1740,2776):
        print("orbit",s,run(s,lib,38),flush=True)
```
