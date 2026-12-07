```python
import ctypes as ct, itertools as it, random, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Solver

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
U=(1<<30)-1
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
aut=[[1<<ix[tuple(sorted((a[u],a[v])))] for u,v in E]
     for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
inc=[[i for i,e in enumerate(E) if v in e] for v in range(12)]
im=[sum(1<<i for i in q) for q in inc]
L=[0]
for d in range(1,7):
    new=[]; seen=set()
    for s in L:
        for i in bits(U^s):
            t=s|1<<i
            if t in seen: continue
            I=list(bits(t))
            orb={sum(a[j] for j in I) for a in aut}
            seen.update(orb)
            if all((m&t).bit_count()<=2 for m in im) and nx.is_bipartite(nx.Graph([E[j] for j in I])):
                new.append(min(orb))
    L=sorted(new)
L=[s for s in L if not nx.is_connected(nx.Graph([E[j] for j in bits(s)]))]
assert len(L)==2583
free=[tuple(sorted(q)) for q in nx.find_cliques(nx.complement(G))]
assert all(len(q)<=3 for q in free)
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
assert len(pats)==872
src=r'''
#include <cstdint>
#include <algorithm>
#include <array>
using namespace std; using U=uint64_t;
int V[35],nr[12][5],er[12][5],P[30],out[12],nodes,limit;
U adj[2][5][35];int broad;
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
   for(int i=0;i<5;i++){int u=nr[v][i];h[u]&=adj[broad][P[er[v][i]]][t];if(!h[u]){ok=false;break;}}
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
 for(int q=0;q<2;q++)for(int l=1;l<=4;l++)for(int a=0;a<35;a++)for(int b=0;b<35;b++){
    int r=__builtin_popcount((unsigned)(V[a]&V[b]));
    if(3-l<=r&&r<=4-l&&(!q||l==4||r==1||r==2))adj[q][l][a]|=U(1)<<b;
 }
}
extern "C" int color(int*p,int*ans,int lim,unsigned sd,int q){
 seed=sd|1;limit=lim;nodes=0;copy(p,p+30,P);broad=q;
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
// Truth table of the entire feasible star, conditioned only on neighbor colors.
// The variable order is increasing edge index; nonunit labels are ternary digits.
extern "C" void star(int v,int*c,unsigned long long*res){
 U mask[5][4][4]={};int m=0,loc[5];
 for(int j=0;j<5;j++){loc[j]=P[er[v][j]]==4?-1:m++;}
 int lim=1;for(int j=0;j<m;j++)lim*=3;
 for(int x=0;x<lim;x++){
   int t=x;
   for(int j=0;j<m;j++){mask[j][1+t%3][x/64]|=U(1)<<(x%64);t/=3;}
 }
 for(int h=0;h<4;h++)res[h]=0;
 for(int T:V){
  U a[4]={~U(0),~U(0),~U(0),~U(0)};bool ok=true;
  for(int j=0;j<5;j++){
   int r=__builtin_popcount((unsigned)(T&c[nr[v][j]])),k=loc[j];
   if(k<0){if(r){ok=false;break;} continue;}
   for(int h=0;h<4;h++){
    U z=0;for(int l=1;l<=3;l++)if(3-l<=r&&r<=4-l)z|=mask[k][l][h];
    a[h]&=z;
   }
  }
  if(ok)for(int h=0;h<4;h++)res[h]|=a[h];
 }
}
'''
def solve(s,lib,stop):
    J=list(bits(U^s)); cl=[]; why=defaultdict(set)
    for i in J:
        t=[3*i+l for l in (1,2,3)]
        cl.append(t);cl.extend([-a,-b] for a,b in it.combinations(t,2))
    for cm,f,t in pats:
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
    rng=random.Random(710995+s)
    branches={}; stars={}; steps=0
    freecuts=[(q,tuple(i for i in J if all(v not in q for v in E[i]))) for q in free]
    js=[tuple(i for i in inc[v] if i in J) for v in range(12)]
    buf=(ct.c_ulonglong*4)(); c=(ct.c_int*12)()
    with Solver(name="g4",bootstrap_with=cl) as sol:
        # Return a positive literal which may be selected only if this exact
        # ternary predicate holds. None = always true, 0 = always false.
        def pred(q,truth):
            nonlocal z
            if not truth:return 0
            span=3**len(q)
            if truth==(1<<span)-1:return None
            key=(q,truth)
            if key in branches:return branches[key]
            i=q[-1]; w=span//3; m=(1<<w)-1
            children=[pred(q[:-1],(truth>>(w*k))&m) for k in range(3)]
            if children[0]==children[1]==children[2]:return children[0]
            if all(x in (0,None) for x in children):
                which=[k+1 for k,x in enumerate(children) if x is None]
                lit=3*i+which[0] if len(which)==1 else -(3*i+6-sum(which))
            else:
                z+=1;lit=z
                for k,x in enumerate(children,1):
                    if x is not None:
                        sol.add_clause([-lit,-(3*i+k)]+([x] if x else []))
            branches[key]=lit
            return lit
        while time.monotonic()<stop:
            if not sol.solve():return "all",steps,None
            mod=set(sol.get_model()[:90])
            p=[4 if s>>i&1 else next(l for l in (1,2,3) if 3*i+l in mod) for i in range(30)]
            P=(ct.c_int*30)(*p)
            if not any(lib.color(P,c,limit,rng.getrandbits(31),broad)
                       for limit,broad in ((400,1),(1200,0),(50000,0),(500000,0))):
                return "needs pricing",steps,''.join(map(str,p))
            ov=[(c[u]&c[v]).bit_count() for u,v in E]
            assert all(3-l<=r<=4-l for l,r in zip(p,ov))
            steps+=1
            rej=[(-(3*i+3),3*i+1,3*i+3,-(3*i+1))[r] for i,r in enumerate(ov)]
            fail=[]
            for v,q in enumerate(js):
                lib.star(v,c,buf)
                truth=sum(int(buf[h])<<(64*h) for h in range(4))
                full=(1<<(3**len(q)))-1
                key=(v,truth)
                if key not in stars:stars[key]=pred(q,full^(truth&full))
                f=stars[key]
                assert f is not None
                fail.append(f)
            # Each clause rules out all completions by a different maximal
            # independent set of free terminals, not just the best-rated two.
            for q,rest in freecuts:
                sol.add_clause([rej[i] for i in rest]+[fail[v] for v in q if fail[v]])
        return "time",steps,None

with tempfile.TemporaryDirectory(prefix="stars_dd_") as d:
    path=Path(d)
    (path/"c.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-shared","-fPIC","-O3",str(path/"c.cpp"),"-o",str(path/"c.so")],check=True)
    lib=ct.CDLL(str(path/"c.so"));lib.init((ct.c_int*60)(*(v for e in E for v in e)))
    start=time.monotonic(); states=Counter(); done=[]; exceptional=[]
    for j,s in enumerate(L):
        if time.monotonic()-start>260:break
        st,k,ex=solve(s,lib,min(start+264,time.monotonic()+8))
        states[st]+=1
        if st=="all":done.append(k)
        else:exceptional.append((j,s,st,k,ex))
        if j%60==0:
            print(j,s,st,k,"done",len(done),"elapsed",round(time.monotonic()-start,1),flush=True)
    print("six-unit sorted index range",0,sum(states.values())-1,"outcomes",dict(states),
          "colorings used in completed strata",sum(done),"max pivots",max(done,default=0),
          "exceptions",exceptional[:40],flush=True)
```
