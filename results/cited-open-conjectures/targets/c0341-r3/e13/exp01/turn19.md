```python
import itertools as it, math, time, ctypes, shutil, tempfile, subprocess
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v): return ix[min(u,v),max(u,v)]
stars = [tuple(sorted(edge(u,v) for v in G[u])) for u in range(12)]
nb = [tuple(E[e][0]^E[e][1]^u for e in stars[u]) for u in range(12)]
sm = [sum(1<<e for e in ss) for ss in stars]
pairs = [(1<<u)|(1<<v) for u,v in E]
inds = [sum(1<<m for m in range(4096) if m&q!=q) for q in pairs]
cross = [sum(1<<m for m in range(4096) if (m&q).bit_count()==1) for q in pairs]
aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
im = np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
lut = np.zeros((3,1024,120),np.uint32)
for j in range(3):
    for x in range(1,1024):
        b=x&-x
        lut[j,x]=lut[j,x^b]|im[10*j+b.bit_length()-1]
def orbit(x): return lut[0,x&1023]|lut[1,(x>>10)&1023]|lut[2,x>>20]
def component_count(s):
    comps=[]
    while s:
        b=s&-s; s^=b
        q=pairs[b.bit_length()-1]; m=q
        for z in comps:
            if z&q: m|=z
        comps=[z for z in comps if not z&q]+[m]
    return len(comps)
jobs={5:[],6:[],7:[]}
reps=np.array([0],np.uint32)
bits=np.array([1<<e for e in range(30)],np.uint32)
for k in range(1,8):
    more=reps[:,None]|bits
    xx=np.unique(more[more!=reps[:,None]])
    xx=np.unique(np.concatenate([orbit(x).min(axis=1) for x in np.array_split(xx,1+len(xx)//1024)]))
    keep=[]
    for s in map(int,xx):
        if any((z&s).bit_count()>2 for z in sm): continue
        ii=cc=(1<<4096)-1
        for e in range(30):
            if s>>e&1: ii&=inds[e]; cc&=cross[e]
        if not cc: continue
        keep.append(s)
        if k>=5 and component_count(s)>1 and ii.bit_count()!={5:972,6:729,7:648}[k]:
            jobs[k].append((ii.bit_count(),s,len(np.unique(orbit(s)))))
    reps=np.array(keep,np.uint32)
for k in jobs: jobs[k].sort()
assert jobs[7][3194][:2]==(800,313382)
jobs[7]=jobs[7][3195:]
print("continuation: remaining orbit counts",[(k,len(jobs[k])) for k in (7,6,5)],flush=True)

cycles=[]
def dfs(P):
    u=P[-1]
    if len(P)>=3 and G.has_edge(u,P[0]):
        if P[1]<u:
            cycles.append(tuple(edge(v,w) for v,w in zip(P,P[1:]+P[:1])))
        return
    for v in G[u]:
        if v>P[0] and v not in P and not any(G.has_edge(v,w) for w in P[1:-1]): dfs(P+[v])
for u in G: dfs([u])
assert Counter(map(len,cycles))=={3:20,5:12,6:40}
def comps(n,k):
    if k==1: yield (n,)
    else:
        for i in range(1,n-k+2):
            for t in comps(n-i,k-1): yield (i,)+t
lo=lambda e:2*e+1
hi=lambda e:2*e+2
tables=[]
for c in cycles:
    tab={}
    lengths=list(comps(7,len(c)))
    for pat in range(1<<len(c)):
        s=sum(1<<e for j,e in enumerate(c) if pat>>j&1); clauses=set()
        for vals in lengths:
            cl=[]
            for e,l in zip(c,vals):
                if s>>e&1:
                    if not l%2: break
                elif l%2:
                    if l==1: break
                    if l==3: cl.append(-hi(e))
                    if l==5: cl.append(lo(e))
                else:
                    if l==2: cl.append(-lo(e))
                    if l==4: cl.append(hi(e))
            else: clauses.add(tuple(sorted(cl)))
        tab[s]=clauses
    tables.append((sum(1<<e for e in c),tab))
at=[[i for i,(m,T) in enumerate(tables) if m>>e&1] for e in range(30)]
P=[c for c in range(128) if c.bit_count()==3]
O=np.array([[(x&y).bit_count() for y in P] for x in P],np.int8)
walk=[np.eye(35,dtype=bool)]
for _ in range(8): walk.append(walk[-1]@(O==0))
ok=np.array([np.zeros((35,35),bool)]+[walk[2*p]&walk[9-2*p] for p in (1,2,3,4)])
assert all(np.array_equal(ok[p],(3-p<=O)&(O<=4-p)) for p in range(1,5))
possible=np.array([[sum(1<<i for i in range(35) if ok[p,i,j]) for j in range(35)]
                   for p in range(5)],np.uint64)
Js=[J for J in it.combinations(range(12),3) if all(not G.has_edge(u,v) for u,v in it.combinations(J,2))]
cores=[[e for e,(u,v) in enumerate(E) if u not in J and v not in J] for J in Js]
pindex={c:i for i,c in enumerate(P)}

# Optional native finite-domain coloring search. It only supplies witnesses;
# every output is checked in Python, and exhaustion never certifies failure.
lib=None
cc=shutil.which("cc")
tmp=tempfile.TemporaryDirectory()
if cc:
    src=r'''
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
static U allow[30][35], base[5][35], ex[5][35];
static int N[12][5], E[12][5], O[35][35], first[2], ans[12], budget;
void init(int *n,int *e,int *o){
 memcpy(N,n,sizeof N); memcpy(E,e,sizeof E); memcpy(O,o,sizeof O);
 for(int p=1;p<=4;p++)for(int x=0;x<35;x++)for(int y=0;y<35;y++){
  int r=O[x][y]; if(r>=3-p && r<=4-p){
    base[p][x]|=1ULL<<y;
    if((p!=1||r==2)&&(p!=3||r==1))ex[p][x]|=1ULL<<y;
  }
 }
}
static int rec(U *d,int todo){
 if(!todo)return 1;
 if(--budget<0)return 0;
 int v=-1,small=100;
 for(int u=0;u<12;u++)if(todo>>u&1){
  int z=__builtin_popcountll(d[u]); if(z<small){small=z;v=u;}
 }
 if(!small)return 0;
 int rem=todo^(1<<v);
 for(U h=d[v];h && budget>=0;h&=h-1){
  int x=__builtin_ctzll(h),good=1; U b[12];memcpy(b,d,12*sizeof(U));
  for(int j=0;j<5;j++){
   int u=N[v][j]; if(rem>>u&1){
    b[u]&=allow[E[v][j]][x]; if(!b[u]){good=0;break;}
   }
  }
  if(good&&rec(b,rem)){ans[v]=x;return 1;}
 }
 return 0;
}
int witness(int *p,int prefs,int u,int v,int x,int y,int lim,int *out){
 for(int i=0;i<30;i++)memcpy(allow[i],prefs>>i&1?ex[p[i]]:base[p[i]],35*sizeof(U));
 U d[12];for(int i=0;i<12;i++)d[i]=(1ULL<<35)-1;
 d[u]=1ULL<<x;d[v]=1ULL<<y;budget=lim;
 if(!rec(d,4095))return 0;
 memcpy(out,ans,sizeof ans);return 1;
}
static unsigned char rows[12][5][243];static int nr[12],widths[30];
void domains(int *ds){
 for(int e=0;e<30;e++)widths[e]=ds[e];
 for(int u=0;u<12;u++){
  int stride=1;
  for(int j=4;j>=0;j--){
   int m=ds[E[u][j]], vals[4],n=0;
   for(int p=1;p<=4;p++)if(m>>p&1)vals[n++]=p;
   for(int t=0;t<243;t++)rows[u][j][t]=vals[t/stride%n];
   stride*=n;
  }
  nr[u]=stride;
 }
}
void project(int *col,U *bits,int *counts){
 memset(bits,0,48*sizeof(U));
 for(int u=0;u<12;u++){
  int n=0;
  for(int t=0;t<nr[u];t++){
   U h=(1ULL<<35)-1;
   for(int j=0;j<5;j++)h&=base[rows[u][j][t]][col[N[u][j]]];
   if(h){bits[u*4+t/64]|=1ULL<<(t%64);n++;}
  }
  counts[u]=n;
 }
}
'''
    path=tmp.name+"/kernel.so"
    probe=subprocess.run([cc,"-O3","-shared","-fPIC","-std=c99","-x","c","-","-o",path],
                         input=src,text=True,capture_output=True)
    if probe.returncode==0:
        lib=ctypes.CDLL(path)
        ip=ctypes.POINTER(ctypes.c_int32)
        up=ctypes.POINTER(ctypes.c_uint64)
        def ptr(a): return a.ctypes.data_as(ip)
        lib.init.argtypes=[ip,ip,ip]
        lib.witness.argtypes=[ip]+[ctypes.c_int]*6+[ip]
        lib.domains.argtypes=[ip]
        lib.project.argtypes=[ip,up,ip]
        lib.init(ptr(np.array(nb,np.int32)),ptr(np.array(stars,np.int32)),ptr(O.astype(np.int32)))
print("native witness acceleration",lib is not None,flush=True)

inn=Solver(name="g4"); nv=it.count(1)
X=[[next(nv) for _ in range(7)] for u in G]
def le(xs,k,g=0):
    for J in it.combinations(xs,k+1):
        inn.add_clause(([-g] if g else [])+[-v for v in J])
for xs in X: le(xs,3); le([-v for v in xs],4)
guard={}
for e,(u,v) in enumerate(E):
    ov=[]
    for x,y in zip(X[u],X[v]):
        z=next(nv); ov.append(z)
        for cl in ([-z,x],[-z,y],[-x,-y,z]): inn.add_clause(cl)
    for p in range(1,5):
        g=guard[e,p]=next(nv)
        if p<3: le([-z for z in ov],4+p,g)
        if p>1: le(ov,4-p,g)
fail=[(-hi(e),lo(e),hi(e),-lo(e)) for e in range(30)]
EU,EV=np.array(E).T
@lru_cache(None)
def labelrows(ds):
    a=np.array(list(it.product(*ds)),np.int8)
    return tuple(a[:,j].copy() for j in range(5))

def run(s,deadline):
    U=[e for e in range(30) if not s>>e&1]
    old=set().union(*(T[s&m] for m,T in tables))
    H=nx.Graph(); H.add_nodes_from(G); H.add_edges_from(E[e] for e in range(30) if s>>e&1)
    D=[]
    for e,(u,v) in enumerate(E):
        if s>>e&1: D.append((4,)); continue
        ds=(1,2,3)
        if nx.has_path(H,u,v):
            d=nx.shortest_path_length(H,u,v)
            ds=tuple(p for p in ds if (2*p+d>=9 if d%2 else 9-2*p+d>=9))
        if not ds: return "all",0
        D.append(ds)
    u0,v0=E[(s&-s).bit_length()-1]
    fixed=[x if j in rr else -x for w,rr in ((u0,range(3)),(v0,range(3,6)))
           for j,x in enumerate(X[w])]
    base=[[-lo(e),-hi(e)] for e in U]+list(old)
    for e in U:
        if 1 not in D[e]: base.append([-lo(e)])
        if 2 not in D[e]: base.append([lo(e),hi(e)])
        if 3 not in D[e]: base.append([-hi(e)])
    if lib: lib.domains(ptr(np.array([sum(1<<p for p in ds) for ds in D],np.int32)))
    rows=[labelrows(tuple(D[e] for e in ss)) for ss in stars]
    varstars=[tuple(e for e in ss if len(D[e])>1) for ss in stars]
    ids=it.count(61)
    cores2=[[e for e in core if len(D[e])>1] for core in cores]
    best=min(range(len(Js)),key=lambda j:math.prod(len(D[e]) for e in cores2[j]))
    prefmask=sum(1<<e for e in cores2[best])
    bitsout=np.zeros((12,4),np.uint64); counts=np.zeros(12,np.int32)
    col=np.zeros(12,np.int32)
    nc=0
    with Solver(name="g4",bootstrap_with=base) as out:
        @lru_cache(None)
        def bad(C):
            if len(C)==1: return -C[0]
            g=next(ids)
            for x in C: out.add_clause([-g,-x])
            return g
        def obligation(pre,dam):
            if () not in dam: out.add_clause(pre+[bad(r) for r in sorted(dam)])
        for e in U:
            z=s|1<<e
            if 3 in D[e] and (component_count(z)>1 or any((z&m).bit_count()>=3 for m in sm)):
                changed=set()
                for j in at[e]:
                    mask,tab=tables[j]; changed.update(tab[z&mask])
                obligation([-hi(e)],changed-old)
            if len(D[e])==3:
                dam=set()
                for r in old:
                    for lit in (-lo(e),-hi(e)):
                        if lit in r: dam.add(tuple(x for x in r if x!=lit))
                obligation([lo(e),hi(e)],dam)
        @lru_cache(None)
        def pred(ee,m):
            if not m: return 0
            n=math.prod(len(D[e]) for e in ee)
            if m==(1<<n)-1: return -1
            e=ee[0]; n//=len(D[e]); sub=(1<<n)-1
            ch=[pred(ee[1:],(m>>(j*n))&sub) for j in range(len(D[e]))]
            if len(set(ch))==1: return ch[0]
            g=next(ids)
            for p,h in zip(D[e],ch):
                if h==0: continue
                pre=[-lo(e)] if p==1 else [-hi(e)] if p==3 else [lo(e),hi(e)]
                out.add_clause(pre+([] if h==-1 else [-h])+[g])
            return g
        while out.solve():
            if nc%32==0 and time.monotonic()>deadline: return "unfinished",nc
            mod=set(out.get_model()[:60])
            p=[4 if s>>e&1 else 1 if lo(e) in mod else 3 if hi(e) in mod else 2 for e in range(30)]
            assert all(p[e] in D[e] for e in range(30))
            found=False
            if lib:
                pa=np.array(p,np.int32)
                for pref,lim in (((1<<30)-1,70),(prefmask,350),(0,1400)):
                    if lib.witness(ptr(pa),pref,u0,v0,pindex[7],pindex[56],lim,ptr(col)):
                        found=True; break
            if not found:
                if not inn.solve(assumptions=fixed+[guard[e,p[e]] for e in range(30)]):
                    print("UNSCALED FAILURE; NOT A FRACTIONAL CERTIFICATE",s,"".join(map(str,p)),flush=True)
                    return "price",nc
                val=inn.get_model()
                col[:]=[pindex[sum(1<<j for j,x in enumerate(xs) if val[x-1]>0)] for xs in X]
            rs=O[col[EU],col[EV]].tolist()
            assert all(3-p[e]<=rs[e]<=4-p[e] for e in range(30))
            if lib:
                lib.project(ptr(col),bitsout.ctypes.data_as(up),ptr(counts))
            else:
                for u in G:
                    q=[possible[t,col[v]] for t,v in zip(rows[u],nb[u])]
                    g=(q[0]&q[1]&q[2]&q[3]&q[4])!=0
                    counts[u]=g.sum()
                    bb=np.packbits(g,bitorder="little").tobytes().ljust(32,b"\0")
                    bitsout[u]=np.frombuffer(bb,dtype="<u8")
            # Pick the projection covering the greatest number of domain
            # assignments, not just the one with the fewest fixed edges.
            widths=[sum(3-j<=rs[e]<=4-j for j in ds) for e,ds in enumerate(D)]
            scores=[int(counts[u])/math.prod(widths[e] for e in stars[u]) for u in range(12)]
            ranks=[scores[u]*scores[v]*scores[w] for u,v,w in Js]
            j=max(range(len(Js)),key=ranks.__getitem__)
            alt=max((t for t in range(len(Js)) if t!=j),key=ranks.__getitem__)
            for t in ((j,alt) if ranks[alt]>=0.75*ranks[j] else (j,)):
                cl=[fail[e][rs[e]] for e in cores2[t] if widths[e]!=len(D[e])]
                for u in Js[t]:
                    m=int.from_bytes(bitsout[u].astype("<u8",copy=False).tobytes(),"little")
                    idx=0
                    for e in varstars[u]: idx=idx*len(D[e])+D[e].index(p[e])
                    assert m>>idx&1
                    g=pred(varstars[u],m)
                    if g!=-1: cl.append(-g)
                out.add_clause(cl)
            nc+=1
        pred.cache_clear(); bad.cache_clear()
        return "all",nc

for k in (7,6,5):
    done=[]
    for n,s,o in jobs[k]:
        if time.monotonic()-start>282: break
        status,c=run(s,start+284)
        if status!="all":
            print("stopped",k,n,s,status,c,flush=True); break
        done.append((n,s,o,c))
        if len(done) in (1,100) or len(done)%500==0:
            print("size",k,"completed",len(done),"latest",done[-1],"seconds",
                  round(time.monotonic()-start,1),flush=True)
    print("new unconditional zero-gap orbits",k,len(done),"of",len(jobs[k]),
          "labeled skeletons",sum(t[2] for t in done),"coloring witnesses",sum(t[3] for t in done),
          "last",done[-1][:2] if done else None,"strata",sorted(Counter(t[0] for t in done).items()),
          flush=True)
    if len(done)!=len(jobs[k]): break
inn.delete()
tmp.cleanup()
```
