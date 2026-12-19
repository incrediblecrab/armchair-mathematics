```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Test a SINGLE triangle-free 12-set T in the minimum-degree-seven
# branches. Outside T no vertex meets all red triangles, by turn 9.
# Consequently the outside red graph contains at least one of:
# a K4, two disjoint triangles, or triangles 012,034,135 (a 3-sun).
# Indeed, if two triangles meet in one point, take a third missing
# that point. Unless disjointness occurs, it uses one point from each
# wing; using two points of one wing instead gives a K4. If every pair
# meets in two points, no common point forces the four triples of a K4.
cores = {
    "K4": list(combinations(range(4),2)),
    "2K3": sorted(set(combinations(range(3),2)) | set(combinations(range(3,6),2))),
    "sun": sorted({e for q in [(0,1,2),(0,3,4),(1,3,5)] for e in combinations(q,2)})
}
# Verify the core lemma on ALL six-vertex red graphs. The preceding
# argument, rather than a six-vertex sampling assumption, covers larger n.
coregraphs={}
for name,es in cores.items():
    h=nx.Graph();h.add_edges_from(es);coregraphs[name]=h
from itertools import permutations
E6=list(combinations(range(6),2))
ci={p:1<<i for i,p in enumerate(E6)}
coremasks={sum(ci[tuple(sorted((p[i],p[j])))] for i,j in es)
           for es in cores.values() for p in permutations(range(6))}
tri=[(sum(ci[e] for e in combinations(q,2)),set(q)) for q in combinations(range(6),3)]
counts=Counter()
for g in range(1<<15):
    ts=[q for m,q in tri if m&g==m]
    if ts and not set.intersection(*ts):
        assert any(m&g==m for m in coremasks)
        counts["no common vertex"]+=1
print("core-cover direct six-vertex check",dict(counts),flush=True)

src=r'''
#include <cstdio>
using U=unsigned;
U red[12];
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
U low(int k){return (1u<<k)-1;}
void dfs(int j,U m,U z,int E){
    if(j==0){
        if(E>=36)for(int i=0;i<12;i++)printf("%x%c",red[i],i==11?'\n':' ');
        return;
    }
    U rows=low(j),Z=z&rows;
    if(pc(Z)>1||(Z&&j-id(Z)>5))return;
    if(E+j+(j<10?j:10)-1+pc(rows&2046u&~m)+pc(rows&1020u&~z)<36)return;
    U may=0;
    for(int i=0;i<j;i++)
        if(!(red[i]&red[j])&&pc(red[i])<5)may|=1u<<i;
    if(Z&~may)return;
    U free=may&~Z;
    int room=5-pc(red[j])-pc(Z);
    if(room<0)return;
    for(U sub=free;;sub=(sub-1)&free){
        if(pc(sub)<=room){
            U R=Z|sub,S=rows&~R,o=S&m,save=red[j];
            red[j]|=R;
            for(U x=R;x;x&=x-1)red[id(x)]|=1u<<j;
            dfs(j-1,m|(S&(S-1)),z|(o?S&~low(id(o)+1):0),E+pc(S));
            for(U x=R;x;x&=x-1)red[id(x)]^=1u<<j;
            red[j]=save;
        }
        if(!sub)break;
    }
}
int main(){dfs(11,0,0,0);}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'c.cpp';exe=Path(d)/'c'
    p.write_text(src)
    subprocess.run(['c++','-O3',str(p),'-o',str(exe)],check=True)
    graphs=[tuple(int(s,16) for s in line.split()) for line in
            subprocess.check_output([str(exe)],text=True).splitlines()]
T=range(12); O=range(12,25); V=range(25)
TE=list(combinations(T,2))
reps=[]
for r in graphs:
    g=nx.Graph();g.add_nodes_from(T);g.add_edges_from((i,j) for i,j in TE if r[i]>>j&1)
    if not any(nx.is_isomorphic(g,h) for h,_ in reps):reps.append((g,r))
assert (len(graphs),len(reps))==(301,5)
print("T types (index,blue edges, internal blue degrees):",
      [(i,66-g.number_of_edges(),sorted(11-g.degree(v) for v in T)) for i,(g,r) in enumerate(reps)],flush=True)

class CNF:
    def __init__(self):self.n=1;self.c=[[1]];self.cache={}
    def var(self):self.n+=1;return self.n
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s):return
        s.discard(-1);self.c.append(sorted(s,key=abs))
    def cap(self,ls,k,g=1):
        a=[l for l in ls if abs(l)!=1];k-=ls.count(1)
        if k<0:self.add(-g);return
        if k>=len(a) or g==-1:return
        if k==0:
            for v in a:self.add(-g,-v)
            return
        f=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv)
        self.c.extend(c if g==1 else [-g,*c] for c in f.clauses)
    def atleast(self,ls,k,g=1):self.cap([-v for v in ls],len(ls)-k,g)
    def both(self,a,b):
        if a==-b or -1 in (a,b):return -1
        if a==1 or a==b:return b
        if b==1:return a
        key=tuple(sorted((a,b)))
        if key not in self.cache:
            v=self.cache[key]=self.var()
            self.c.extend([[-v,a],[-v,b],[v,-a,-b]])
        return self.cache[key]
    def lex(self,L,R):
        eq=1
        for a,b in zip(L,R):
            if a==b:continue
            self.add(-eq,-a,b)
            if a==-b:break
            h=self.var()
            self.add(-eq,-a,-b,h);self.add(-eq,a,b,h)
            eq=h

def build(r,budget,core):
    D=2*budget-175
    F=CNF();X={}
    fixed=set(cores[core]);m=max(max(z) for z in fixed)+1
    eT=66-sum(v.bit_count() for v in r)//2
    for i,j in combinations(V,2):
        if j<12:X[i,j]=-1 if r[i]>>j&1 else 1
        elif i>=12 and (i-12,j-12) in fixed:X[i,j]=-1
        else:X[i,j]=F.var()
    def x(i,j):return X[min(i,j),max(i,j)]
    inc=[[x(i,j) for j in V if i!=j] for i in V]
    flags=[]
    for i,row in enumerate(inc):
        F.atleast(row,7);F.cap(row,7+D)
        for k in range(1,D+1):
            h=F.var();flags.append(h)
            F.cap(row,6+k,-h);F.atleast(row,7+k,h)
    F.cap(flags,D);F.atleast(flags,D)
    cross=[x(i,j) for i in T for j in O]
    F.cap(cross,84+D-2*eT)
    F.atleast(cross,max(84-2*eT,budget-eT-42))
    F.cap([X[i,j] for i,j in combinations(O,2)],42)
    for j in O:F.cap([x(i,j) for i in T],42-eT)
    for i in T:
        # A vertex seeing no outsider has at least four global units
        # of excess on itself and its red neighbours: each such neighbour
        # must have two external blue edges, and internal blue degree >=6.
        if D<4:F.atleast([x(i,j) for j in O],1)
        if core=="K4":F.atleast([x(i,j) for j in range(12,16)],1)
    for i,j in TE:
        if r[i]>>j&1:
            F.atleast([-F.both(-x(i,k),-x(j,k)) for k in O],2)
    # A red triangle in O must see a vertex cover of T in blue.
    # This propagates even before the individual incident edges are fixed.
    alpha=max(s.bit_count() for s in range(4096)
              if all(not(r[i]&s) for i in T if s>>i&1))
    for q in combinations(range(12,12+m),3):
        if all(x(a,b)==-1 for a,b in combinations(q,2)):
            F.atleast([x(i,j) for i in T for j in q],12-alpha)
    def cliques(q,can,k,colour):
        if len(q)==k:
            F.add(*(colour*x(a,b) for a,b in combinations(q,2)));return
        for t,a in enumerate(can):
            if len(q)+len(can)-t<k:break
            cliques(q+(a,),[b for b in can[t+1:] if colour*x(a,b)!=1],k,colour)
    cliques((),list(V),5,1)
    # Blue K6 within the 13-set; spanning blue K6's are cut lazily.
    cliques((),list(O),6,-1)
    # Lex leaders for permutations preserving T and the forced core.
    # Use only true twin rows in T or O's forced graph.
    buckets={}
    for i in O:
        # Noncore vertices are fully interchangeable. Core vertices
        # may be exchanged iff their transposition preserves the core.
        for j in range(i+1,25):
            if all((tuple(sorted((i-12,k-12))) in fixed)==
                   (tuple(sorted((j-12,k-12))) in fixed) for k in O if k not in (i,j)):
                cols=[k for k in V if k not in (i,j)]
                F.lex([x(i,k) for k in cols],[x(j,k) for k in cols])
                break
    for i in T:
        for j in range(i+1,12):
            if r[i]==r[j]:
                F.lex([x(i,k) for k in O],[x(j,k) for k in O]);break
    return F,X

def cutmodel(B,X):
    out=[]
    def edge(i,j):return X[min(i,j),max(i,j)]
    def cut(ls):
        a=set(ls)-{-1};assert 1 not in a;out.append(list(a))
    for i,j in combinations(V,2):
        if B[i]>>j&1:continue
        S=[k for k in V if k not in (i,j) and not (B[i]|B[j])>>k&1]
        if len(S)>12:
            cut([edge(i,j),*(edge(v,k) for v in (i,j) for k in S[:13])])
        for a in S:
            q=[k for k in S if k!=a and not B[a]>>k&1]
            if len(q)>=6:
                cut([edge(i,j),edge(i,a),edge(j,a),*(edge(v,k) for v in (i,j,a) for k in q[:6])])
    def bk(q,can):
        if len(q)==6:
            cut([-edge(a,b) for a,b in combinations(q,2)]);return
        while len(q)+can.bit_count()>=6:
            b=can&-can;can-=b;i=b.bit_length()-1
            bk(q+(i,),can&B[i])
    bk((),(1<<25)-1)
    return out

def rup(cs,proof,deadline):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        count=0
        for line in list(proof or [])+['0']:
            if line.startswith('d'):continue
            if count%512==0 and monotonic()>deadline:return None
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-l for l in c])
            if ok:return None
            ck.add_clause(c);count+=1
            if not c:return count

for budget,seconds in ((90,92),(89,150),(88,0)):
    if budget==88:
        print("88, minimum degree seven: already excluded in turn 11",flush=True)
        continue
    D=2*budget-175
    tasks=[]
    immediate=[]
    for ix,(g,r) in enumerate(reps):
        eT=66-g.number_of_edges()
        tau=12-max(s.bit_count() for s in range(4096) if
                   all(not (r[i]&s) for i in T if s>>i&1))
        cap=84+D-2*eT
        for core in cores:
            if (D<4 and cap<12) or (core=="2K3" and cap<2*tau) or (core=="K4" and cap<12):
                immediate.append((ix,core));continue
            tasks.append((ix,core))
    print("budget",budget,"single T: arithmetic exclusions",immediate,"remaining",tasks,flush=True)
    stop=monotonic()+seconds
    for idx,(ix,core) in enumerate(tasks):
        F,X=build(reps[ix][1],budget,core)
        end=monotonic()+max(0,stop-monotonic())/(len(tasks)-idx)
        status="UNKNOWN";totalcuts=0;steps=0
        while monotonic()<end:
            with Solver(name='g4',bootstrap_with=F.c,with_proof=True) as s:
                ans=None
                while ans is None and monotonic()<end:
                    s.conf_budget(1800);ans=s.solve_limited()
                if ans is None:break
                if ans is False:
                    steps=rup(F.c,s.get_proof(),stop)
                    status="RUP checked" if steps else "UNSAT unchecked"
                    break
                pos=set(s.get_model())
                B=[sum(1<<j for j in V if j!=i and X[min(i,j),max(i,j)] in pos) for i in V]
                assert min(v.bit_count() for v in B)==7 and sum(v.bit_count() for v in B)==2*budget
            cuts=cutmodel(B,X)
            if not cuts:
                status="unordered model only"
                print("unordered blue adjacency",budget,ix,core,[hex(v) for v in B],flush=True)
                break
            F.c.extend(cuts);totalcuts+=len(cuts)
        print("budget",budget,"T type",ix,"outside core",core,status,
              "RUP additions",steps,"lazy cuts",totalcuts,flush=True)
```
