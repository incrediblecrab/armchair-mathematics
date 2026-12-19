```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess

# Test a forced subcase of the degree-seven search using the same
# descending-column mark/block recurrence. If e=88 and a red pair has
# 12 common red neighbours T, the 13 vertices outside T have a red
# triangle, and all those triangles have a common vertex:
#   deg_B(T internally) >= 6 at every vertex; e(T)=37 or 38.
#   Only one global vertex has degree 8, the others have degree 7.
#   At least one vertex u of T has no blue edge leaving T (otherwise
#   the sum of the 12 global degrees is >=2e(T)+12 >=86, not <=85).
#   u has at least three red neighbours in T, since deg_B(u)<=8.
#   Choose one, v, of global degree 7. It has at most one external
#   blue edge. Every outside red triangle must meet that edge, since
#   uv is red. Deleting its outside endpoint leaves another 12-set.
# Thus it is useful to test TWO DISJOINT red-triangle-free 12-sets,
# first even without the global minimum-degree assumption.

src=r'''
#include <cstdio>
using U=unsigned;
U red[12];
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
U low(int k){return (1u<<k)-1;}
void dfs(int j,U m,U z,int E){
    if(j==0){
        if(E>=36){
            for(int i=0;i<12;i++)printf("%x%c",red[i],i==11?'\n':' ');
        }
        return;
    }
    U rows=low(j),Z=z&rows;
    if(pc(Z)>1||(Z&&j-id(Z)>5))return;
    int cap=j+(j<10?j:10)-1+pc(rows&2046u&~m)+pc(rows&1020u&~z);
    if(E+cap<36)return;
    U may=0;
    for(int i=0;i<j;i++)
        if(!(red[i]&red[j])&&pc(red[i])<5)may|=1u<<i;
    if(Z&~may)return;
    U free=may&~Z;
    int room=5-pc(red[j])-pc(Z);
    if(room<0)return;
    for(U sub=free;;sub=(sub-1)&free){
        if(pc(sub)<=room){
            U R=Z|sub,S=rows&~R,o=S&m;
            U above=o?S&~low(id(o)+1):0,save=red[j];
            red[j]|=R;
            for(U x=R;x;x&=x-1)red[id(x)]|=1u<<j;
            dfs(j-1,m|(S&(S-1)),z|above,E+pc(S));
            for(U x=R;x;x&=x-1)red[id(x)]^=1u<<j;
            red[j]=save;
        }
        if(!sub)break;
    }
}
int main(){dfs(11,0,0,0);}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'m.cpp';exe=Path(d)/'m'
    p.write_text(src)
    subprocess.run(['c++','-O3',str(p),'-o',str(exe)],check=True)
    text=subprocess.check_output([str(exe)],text=True)
graphs=[tuple(int(s,16) for s in line.split()) for line in text.splitlines()]
assert len(graphs)==len(set(graphs))==301

# Compute every possible blue neighbourhood of a thirteenth vertex c,
# retaining the exact order of the twelve. Bit b of 'extensions' says
# that the 12-bit neighbour mask b works in at least one insertion gap.
ALL=4095
universe=(1<<4096)-1
cont=[sum(1<<b for b in range(4096) if b>>i&1) for i in range(12)]
contains={1<<i:cont[i] for i in range(12)}
contains.update({(1<<i)|(1<<j):cont[i]&cont[j] for i,j in combinations(range(12),2)})
pairs=list(combinations(range(12),2))
ei={p:i for i,p in enumerate(pairs)}
patterns=[]
for gap in range(13):
    order=list(range(12))
    order.insert(gap,12)
    by={}
    for q in combinations(order,6):
        if 12 not in q:continue
        a,b,c,d,e,f=q
        star=internal=0
        for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)):
            if 12 in (i,j):star|=1<<min(i,j)
            else:internal|=1<<ei[tuple(sorted((i,j)))]
        by.setdefault(star,[]).append(internal)
    patterns.append(by)
def extensions(red):
    R=sum(1<<k for k,(i,j) in enumerate(pairs) if red[i]>>j&1)
    out=0
    for by in patterns:
        ok=universe
        for star,internals in by.items():
            if any(not (R&h) for h in internals):
                ok &= ~contains[star]
        out |= ok
    return out

# f_t(A) = minimum total of nonnegative integer weights on A with
# x_u+x_v >= t on every red edge uv in A. This is a lower bound on
# the required number of blue edges across the two blocks: for any
# red edge in c's red neighbours A, its two endpoints must see every
# red edge in the opposite red neighbourhood B, so t=tau(B).
# Compute f exactly by conditioning on the independent zero-weight set.
# Neighbours of a zero can be assigned t; subtract 1 on all remaining
# vertices. The residual demand there is max(0,t-2).
import networkx as nx
def graph(red):
    g=nx.Graph()
    g.add_nodes_from(range(12))
    g.add_edges_from((i,j) for i,j in pairs if red[i]>>j&1)
    return g
reps=[]
neigh=[]
for red in graphs:
    g=graph(red)
    for k,(h,r) in enumerate(reps):
        gm=nx.algorithms.isomorphism.GraphMatcher(g,h)
        if gm.is_isomorphic():
            perm=gm.mapping
            break
    else:
        k=len(reps);reps.append((g,red));neigh.append(set())
        perm=dict(enumerate(range(12)))
    bits=extensions(red)
    while bits:
        one=bits&-bits;bits-=one
        b=one.bit_length()-1
        neigh[k].add(sum(1<<perm[i] for i in range(12) if b>>i&1))
print("ordered 12-sets",len(graphs),"unordered types",len(reps),
      "internal blue sizes",dict(Counter(66-sum(x.bit_count() for x in r)//2 for r in graphs)),flush=True)

# Numerical signatures are invariant under the arbitrary isomorphism
# above, so one mapping per ordered 12-set suffices.
sig=set()
for k,(_,r) in enumerate(reps):
    e=66-sum(x.bit_count() for x in r)//2
    adj=[0]*4096
    alpha=[0]*4096
    inds=[0]
    for s in range(1,4096):
        a=s&-s;i=a.bit_length()-1;u=s-a
        adj[s]=adj[u]|r[i]
        alpha[s]=max(alpha[u],1+alpha[u&~r[i]])
        if alpha[s]==s.bit_count():inds.append(s)
    @lru_cache(None)
    def ft(S,t):
        if not t or not (adj[S]&S):return 0
        if t==1:return S.bit_count()-alpha[S]
        best=S.bit_count()+ft(S,t-2)
        for Z in inds[1:]:
            if Z&~S:continue
            N=adj[Z]&S
            V=S&~(Z|N)
            val=t*N.bit_count()+V.bit_count()+ft(V,t-2)
            if val<best:best=val
        return best
    for b in neigh[k]:
        degree=b.bit_count()
        assert e+degree<=42
        A=ALL^b
        tau=A.bit_count()-alpha[A]
        assert tau>0  # otherwise the 13-set would be red-triangle-free
        costs=tuple(ft(A,t) for t in range(13))
        sig.add((e,degree,tau,costs))
    ft.cache_clear()
print("distinct (internal edges, c-degree, cover size, cover-cost vector) signatures:",
      len(sig),flush=True)

# If the global minimum degree is seven, any vertex of A has at most
# 1+its_global_degree_excess available cross edges (internal degree>=6).
# The excesses on A therefore form a (tau(B)-2)-cover, and vice versa.
# A separate lower bound uses the degree demand on each full 12-set.
for budget in (90,89,88):
    for delta in (7,6):
        count=Counter();examples={}
        for i,P in enumerate(sorted(sig)):
            e,a,ta,f=P
            for E,b,tb,F in sorted(sig)[i:]:
                d=a+b
                if d<delta:continue
                cross=budget-e-E-d
                needed=max(f[tb],F[ta],12*delta-2*e-a,12*delta-2*E-b)
                if cross<needed:
                    count["cross budget excluded"]+=1;continue
                if delta==7 and d-7+f[max(0,tb-2)]+F[max(0,ta-2)]>2*budget-175:
                    count["degree excess excluded"]+=1;continue
                count["survive"]+=1
                examples.setdefault((e,E,a,b,ta,tb),(cross,needed))
        print("budget",budget,"min degree",delta,dict(count),
              "surviving coarse profiles",len(examples),
              "example",next(iter(examples.items()),None),flush=True)
```
