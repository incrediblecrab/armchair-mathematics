```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
import subprocess
import networkx as nx

# Resolve the relaxed two-block profiles by branching on actual edges.
# For two disjoint red-triangle-free 12-sets L,R and singleton c, every
# possible red K5 is {c, ends of a red edge of L, ends of a red edge of R}.
# An unsatisfied such rectangle gives precisely FOUR possible blue cells.
# Also require that every growing cross-neighbourhood can be inserted
# into the opposite ordered block, in a common ordering of that block.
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
    p=Path(d)/'q.cpp'; exe=Path(d)/'q'
    p.write_text(src)
    subprocess.run(['c++','-O3',str(p),'-o',str(exe)],check=True)
    graphs=[tuple(int(s,16) for s in line.split()) for line in
            subprocess.check_output([str(exe)],text=True).splitlines()]
V=range(12); E=list(combinations(V,2)); bit={p:1<<i for i,p in enumerate(E)}
ALL=4095
def bits(b):
    while b:
        x=b&-b;b-=x;yield x.bit_length()-1
def trans(b,pi):
    return sum(1<<pi[i] for i in bits(b))
def ng(r):
    g=nx.Graph();g.add_nodes_from(V);g.add_edges_from((i,j) for i,j in E if r[i]>>j&1)
    return g
def paths(order):
    for a,b,c,d,e,f in combinations(order,6):
        yield ((a,f),(b,f),(b,e),(c,e),(c,d))

univ=(1<<4096)-1
cont={1<<i:sum(1<<s for s in range(4096) if s>>i&1) for i in V}
cont.update({(1<<i)|(1<<j):cont[1<<i]&cont[1<<j] for i,j in E})
patterns=[]
for g in range(13):
    order=list(V);order.insert(g,12);by=defaultdict(set)
    for P in paths(order):
        if not any(12 in p for p in P):continue
        star=internal=0
        for p in P:
            if 12 in p:star|=1<<min(p)
            else:internal|=bit[tuple(sorted(p))]
        by[star].add(internal)
    patterns.append(by)
def ext(r):
    R=sum(bit[i,j] for i,j in E if r[i]>>j&1)
    assert all(any(R&bit[p] for p in P) for P in paths(V))
    assert not any(r[i]&r[j] for i,j in E if r[i]>>j&1)
    out=0
    for by in patterns:
        ok=univ
        for star,ff in by.items():
            if any(not (R&h) for h in ff):ok&=~cont[star]
        out|=ok
    return tuple(bits(out))

# The order identifier is retained: distinct outside vertices may use
# different insertion gaps, but cannot use different orders of a block.
types=[]
for r in graphs:
    g=ng(r)
    for t in types:
        gm=nx.algorithms.isomorphism.GraphMatcher(g,t['g'])
        if gm.is_isomorphic():
            pi=gm.mapping;break
    else:
        t={'g':g,'r':r,'orders':0,'allow':[0]*4096}
        t['aut']=[tuple(a[i] for i in V) for a in
                  nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        types.append(t);pi=dict(enumerate(V))
    masks=[trans(s,pi) for s in ext(r)]
    for aut in t['aut']:
        o=1<<t['orders'];t['orders']+=1
        for s in masks:t['allow'][trans(s,aut)]|=o

roots=[]
for k,t in enumerate(types):
    r=t['r'];e=66-sum(x.bit_count() for x in r)//2
    adj=[0]*4096;alpha=[0]*4096;inds=[]
    for s in range(1,4096):
        x=s&-s;i=x.bit_length()-1;u=s-x
        adj[s]=adj[u]|r[i]
        alpha[s]=max(alpha[u],1+alpha[u&~r[i]])
        if alpha[s]==s.bit_count():inds.append(s)
    @lru_cache(None)
    def ft(S,w):
        if not w or not (adj[S]&S):return 0
        if w==1:return S.bit_count()-alpha[S]
        best=S.bit_count()+ft(S,w-2)
        for Z in inds:
            if not (Z&~S):
                N=adj[Z]&S;U=S&~(Z|N)
                best=min(best,w*N.bit_count()+U.bit_count()+ft(U,w-2))
        return best
    for b,a in enumerate(t['allow']):
        if a and min(trans(b,p) for p in t['aut'])==b:
            s=ALL^b
            roots.append((k,b,e,b.bit_count(),ft(s,1),tuple(ft(s,j) for j in range(13))))
    ft.cache_clear()
print("ordered graphs, unrooted types, rooted types:",len(graphs),len(types),len(roots),
      "labelled orders per unrooted type:",[t['orders'] for t in types],flush=True)

def subcase(P,Q,budget,delta):
    k,b,e,d,tau,fl=P;K,B,E2,D,Tau,fr=Q
    if d+D<delta:return 'coarse',0,None
    limit=budget-e-E2-d-D
    if limit<max(fl[Tau],fr[tau],12*delta-2*e-d,12*delta-2*E2-D):return 'coarse',0,None
    if delta==7 and d+D-7+fl[max(0,Tau-2)]+fr[max(0,tau-2)]>2*budget-175:
        return 'coarse',0,None
    L,R=types[k],types[K]
    degl=[11-L['r'][i].bit_count()+((b>>i)&1) for i in V]
    degr=[11-R['r'][i].bit_count()+((B>>i)&1) for i in V]
    R1=[(i,j) for i,j in globals()['E'] if not ((b>>i|b>>j)&1) and L['r'][i]>>j&1]
    R2=[(i,j) for i,j in globals()['E'] if not ((B>>i|B>>j)&1) and R['r'][i]>>j&1]
    rect=[]
    for i,j in R1:
        for a,h in R2:
            rect.append(tuple(x*12+y for x in (i,j) for y in (a,h)))
    cover=[0]*144
    for m,c in enumerate(rect):
        for v in c:cover[v]|=1<<m
    rows=[0]*12;cols=[0]*12;seen=set()
    nodes=0
    def visit(used,remain,ol,orr,depth):
        nonlocal nodes
        nodes+=1
        if used in seen:return None
        seen.add(used)
        dl=sum(max(0,delta-degl[i]-rows[i].bit_count()) for i in V)
        dr=sum(max(0,delta-degr[i]-cols[i].bit_count()) for i in V)
        if max(dl,dr)+depth>limit:return None
        if not remain:return used
        if depth>=limit:return None
        options={}
        for ix in bits(remain):
            avail=[]
            for v in rect[ix]:
                if v not in options:
                    i,j=divmod(v,12)
                    o1=ol&L['allow'][cols[j]|(1<<i)]
                    o2=orr&R['allow'][rows[i]|(1<<j)]
                    options[v]=(o1,o2) if o1 and o2 else None
                if options[v]:avail.append(v)
            if not avail:return None
            if 'best' not in locals() or len(avail)<len(best):best=avail
            if len(best)==1:break
        for v in sorted(best,key=lambda v:-(remain&cover[v]).bit_count()):
            i,j=divmod(v,12);rows[i]|=1<<j;cols[j]|=1<<i
            ans=visit(used|(1<<v),remain&~cover[v],*options[v],depth+1)
            rows[i]^=1<<j;cols[j]^=1<<i
            if ans is not None:return ans
        return None
    h=visit(0,(1<<len(rect))-1,L['allow'][b],R['allow'][B],0)
    return ('rectangle exclusion' if h is None else 'unresolved'),nodes,h

for budget in (90,89,88):
    for delta in (7,6):
        stats=Counter();nodes=0;example=None
        for j,P in enumerate(roots):
            for Q in roots[j:]:
                result,count,h=subcase(P,Q,budget,delta)
                stats[result]+=1;nodes+=count
                if h is not None and example is None:
                    example=(P[:5],Q[:5],[divmod(v,12) for v in bits(h)])
        print("budget",budget,"min degree >=",delta,dict(stats),"rectangle DFS nodes",nodes,
              "first unresolved partial crossing",example,flush=True)
```
