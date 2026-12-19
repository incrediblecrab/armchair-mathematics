```python
import itertools as I, time, tempfile, pathlib, subprocess
from collections import Counter
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

bases = [
 (24,20,10,5,3),
 (224,208,168,84,42,21,11,7),
 (448,416,336,304,140,74,37,19,15),
 (896,832,672,400,584,324,178,77,43,23),
 (1792,1216,1696,1360,680,340,554,278,169,85,15),
 (1920,1856,1696,1360,680,340,170,85,43,23,15),
 (3840,3712,3392,3264,2848,1232,556,298,149,83,47,31),
 (15872,15616,14976,13632,10912,5456,2728,1364,682,341,171,87,47,31)]
@lru_cache(None)
def bits(m):
    return tuple(i for i in range(m.bit_length()) if m>>i&1)
def census(adj):
    n=len(adj)
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,j) for i in range(n) for j in bits(adj[i]) if j<i)
    C=[sum(1<<i for i in s) for s in nx.find_cliques(nx.complement(G))]
    aut=[tuple(f[i] for i in range(n)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    hit=[[j for j,s in enumerate(C) if s>>i&1] for i in range(n)]
    slack=[9-s.bit_count() for s in C]
    W=[1]*n
    seen=set()
    def gen(i,left):
        if i==n:
            if left: return
            w=tuple(W)
            if w in seen:return
            m=sum(w[u]*w[v] for u,v in G.edges)
            if m<91:return
            orbit={tuple(w[j] for j in p) for p in aut}
            seen.update(orbit)
            yield m,min(orbit)
            return
        bound=min(left,min(slack[j] for j in hit[i]))
        for z in range(left if i==n-1 else 0,bound+1):
            W[i]=1+z
            for j in hit[i]:slack[j]-=z
            yield from gen(i+1,left-z)
            for j in hit[i]:slack[j]+=z
        W[i]=1
    return C,sorted(gen(0,22-n))

# A pair of overlapping red cliques induces at least the following red graph:
# all edges except between exclusive parts 0 and 1; class 2 is the intersection.
# Tabulate the possible first-encounter and reverse-last-encounter permutations.
cpp=r'''
#include <algorithm>
#include <cstdio>
using namespace std;
int N,w[20],lefts[3],rank3[3][3][3]; long long table[36];
void gen(int j,const int *best){
    if(j==N){
        int F[3],L[3],nf=0,nl=0,fs=0,ls=0;
        for(int i=0;i<N;i++){
            int f=w[i],l=w[N-1-i];
            if(!(fs>>f&1)){F[nf++]=f;fs|=1<<f;}
            if(!(ls>>l&1)){L[nl++]=l;ls|=1<<l;}
        }
        table[6*rank3[F[0]][F[1]][F[2]]+rank3[L[0]][L[1]][L[2]]]++;
        return;
    }
    for(int t=0;t<3;t++)if(lefts[t]){
        int next[20],col=1;bool ok=true;
        for(int i=j-1;i>=0;i--){
            next[i]=best[i];
            if(t!=w[i] && t+w[i]==1)continue;
            int forward=1+col,backward=1+best[i];
            if(max(forward,backward)>=10){ok=false;break;}
            next[i]=max(best[i],forward);
            col=max(col,backward);
        }
        if(ok){next[j]=1;w[j]=t;--lefts[t];gen(j+1,next);++lefts[t];}
    }
}
int main(){
    int p[3]={0,1,2},idx=0;
    do{rank3[p[0]][p[1]][p[2]]=idx++;}while(next_permutation(p,p+3));
    int a,b,c;
    while(scanf("%d%d%d",&a,&b,&c)==3){
        lefts[0]=a;lefts[1]=b;lefts[2]=c;N=a+b+c;
        fill(table,table+36,0);int B[20]={};gen(0,B);
        printf("%d %d %d",a,b,c);for(auto x:table)printf(" %lld",x);puts("");
    }
}
'''
allgraphs=[]
shapes=set()
for bi,adj in enumerate(bases):
    C,items=census(adj)
    for m,wt in items:
        sizes={s:sum(wt[i] for i in bits(s)) for s in C}
        rules=[]
        for s,t in I.combinations(C,2):
            c=s&t
            if not c:continue
            k=sum(wt[i] for i in bits(c))
            a,b=sizes[s]-k,sizes[t]-k
            if a+b+k<10:continue
            x,y=s^c,t^c
            if a>b:a,b,x,y=b,a,y,x
            shape=(a,b,k)
            shapes.add(shape)
            rules.append((shape,(x,y,c)))
        allgraphs.append((bi,m,wt,rules))
    print("basis",bi,len(items),flush=True)
assert len(allgraphs)==608
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"tab.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"tab.cpp"),"-o",str(p/"tab")],check=True)
    data="".join("%d %d %d\n"%t for t in sorted(shapes))
    out=subprocess.run([str(p/"tab")],input=data,text=True,capture_output=True,check=True)
tables={}
for line in out.stdout.splitlines():
    a,b,c,*v=map(int,line.split())
    if any(n==0 for n in v):tables[a,b,c]=tuple(i for i,n in enumerate(v) if not n)
    if a+c==b+c==9:print("9/9 shape",(a,b,c),"admissible words",sum(v),"endpoint patterns",sum(x>0 for x in v))
print("nontrivial shape count",len(tables),"of",len(shapes),flush=True)

perm=list(I.permutations(range(3)))
def order_test(wt,rules):
    n=len(wt)
    F=list(range(n));L=F.copy();nv=n
    for i,x in enumerate(wt):
        if x>1:L[i]=nv;nv+=1
    # F[i],L[i] are the actual first and last vertices of class i.
    # An arbitrary total order on these endpoints; no host symmetry imposed.
    var=0;lt={}
    solver=Solver(name="g4")
    def fresh():
        nonlocal var
        var+=1
        return var
    def add(c):solver.add_clause(c)
    for i,j in I.combinations(range(nv),2):
        v=fresh();lt[i,j]=v;lt[j,i]=-v
    for i,j,k in I.combinations(range(nv),3):
        add([-lt[i,j],-lt[j,k],lt[i,k]])
        add([lt[i,j],lt[j,k],-lt[i,k]])
    for i in range(n):
        if F[i]!=L[i]:add([lt[F[i],L[i]]])
    def conj(xs):
        if len(xs)==1:return xs[0]
        u=fresh()
        for v in xs:add([-u,v])
        add([u]+[-v for v in xs])
        return u
    @lru_cache(None)
    def earlier(a,b,side):
        # min_left(a)<min_left(b), or max_right(a)>max_right(b).
        if a>b:return -earlier(b,a,side)
        P=(F,L)[side]
        sg=(1,-1)[side]
        return -conj([-conj([sg*lt[P[i],P[j]] for j in bits(b)]) for i in bits(a)])
    used=0
    for shape,T in rules:
        if shape not in tables:continue
        used+=1
        for h in tables[shape]:
            lits=[]
            for side,q in enumerate((h//6,h%6)):
                i,j,k=perm[q]
                lits += [-earlier(T[i],T[j],side),-earlier(T[j],T[k],side)]
            add(lits)
    sat=solver.solve()
    solver.delete()
    return sat,used
stats=Counter()
surv=[]
start=time.monotonic()
for bi,m,wt,rules in allgraphs:
    sat,used=order_test(wt,rules)
    stats[bi,sat]+=1
    if sat:surv.append((bi,m,wt))
print("endpoint relaxation by (basis,SAT)",sorted(stats.items()))
print("survivors by blue edges",sorted(Counter(m for _,m,_ in surv).items()))
print("first surviving parameters",surv[:8],"seconds",round(time.monotonic()-start,2))
```
