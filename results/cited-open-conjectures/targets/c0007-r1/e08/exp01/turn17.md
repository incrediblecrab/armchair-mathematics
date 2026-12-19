```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver

# Inside A=N_red(v) at a degree-six root, a 12-set T may be forced
# in one of two ways: a degree-five vertex in A, or two red-adjacent
# vertices of C=N_blue(v) with 12 common red neighbours in A. These
# two cases cover the entire 88-edge branch by the zero in turn 16:
# the only changes made in mode 1 were to disallow exactly these events.
# In both cases T is the common red neighbourhood of an actual red
# pair. Retain the identity of that pair, not just the size of T.

src=r'''
#include <cstdio>
using U=unsigned;
U red[12];
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
U low(int k){return (1u<<k)-1;}
void dfs(int j,U m,U z,int E){
    if(!j){
        if(E>=36)for(int i=0;i<12;i++)printf("%x%c",red[i],i==11?'\n':' ');
        return;
    }
    U rows=low(j),Z=z&rows;
    if(pc(Z)>1||(Z&&j-id(Z)>5))return;
    if(E+j+(j<10?j:10)-1+pc(rows&2046u&~m)+pc(rows&1020u&~z)<36)return;
    U may=0;for(int i=0;i<j;i++)if(!(red[i]&red[j])&&pc(red[i])<5)may|=1u<<i;
    if(Z&~may)return;
    U free=may&~Z;int room=5-pc(red[j])-pc(Z);
    if(room<0)return;
    for(U sub=free;;sub=(sub-1)&free){
        if(pc(sub)<=room){
            U R=Z|sub,S=rows&~R,o=S&m,save=red[j];
            red[j]|=R;for(U x=R;x;x&=x-1)red[id(x)]|=1u<<j;
            dfs(j-1,m|(S&(S-1)),z|(o?S&~low(id(o)+1):0),E+pc(S));
            for(U x=R;x;x&=x-1)red[id(x)]^=1u<<j;red[j]=save;
        }
        if(!sub)break;
    }
}
int main(){dfs(11,0,0,0);}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'t.cpp';ex=Path(d)/'t';p.write_text(src)
    subprocess.run(['c++','-O3',str(p),'-o',str(ex)],check=True)
    graphs=[tuple(int(s,16) for s in l.split()) for l in
            subprocess.check_output([str(ex)],text=True).splitlines()]
V=range(25);T=range(12);v=12;Z=range(13,19);C=range(19,25);U=range(12,25)
TE=list(combinations(T,2));E=list(combinations(V,2))
def bits(s):
    while s:
        b=s&-s;s-=b;yield b.bit_length()-1
def trans(s,p):return sum(1<<p[i] for i in bits(s))
univ=(1<<4096)-1
contains={1<<i:sum(1<<b for b in range(4096) if b>>i&1) for i in T}
contains.update({1<<i|1<<j:contains[1<<i]&contains[1<<j] for i,j in TE})
rank={p:1<<i for i,p in enumerate(TE)}
patterns=[]
for gap in range(13):
    order=list(T);order.insert(gap,12);by={}
    for a,b,c,d,e,f in combinations(order,6):
        if 12 not in (a,b,c,d,e,f):continue
        star=internal=0
        for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)):
            if 12 in (i,j):star|=1<<min(i,j)
            else:internal|=rank[tuple(sorted((i,j)))]
        by.setdefault(star,set()).add(internal)
    patterns.append(by)
types=[]
for r in graphs:
    g=nx.Graph();g.add_nodes_from(T);g.add_edges_from(p for p in TE if r[p[0]]>>p[1]&1)
    for t in types:
        gm=nx.algorithms.isomorphism.GraphMatcher(g,t['g'])
        if gm.is_isomorphic():pi=gm.mapping;break
    else:
        t={'g':g,'r':r,'allow':set(),'aut':list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())}
        types.append(t);pi=dict(enumerate(T))
    R=sum(rank[p] for p in g.edges);ok=0
    for by in patterns:
        a=univ
        for s,hs in by.items():
            if any(not (R&h) for h in hs):a&=~contains[s]
        ok|=a
    t['allow'].update(trans(b,pi) for b in bits(ok))
for t in types:
    t['allow']={trans(s,p) for s in t['allow'] for p in t['aut']}
    t['minbad']=[s for s in range(4096) if s not in t['allow']
                 and all(s^(1<<i) in t['allow'] for i in bits(s))]
assert len(graphs)==301 and len(types)==5
print("T index, internal edges, allowed labelled stars, minimal forbidden stars:",
      [(k,66-t['g'].number_of_edges(),len(t['allow']),len(t['minbad'])) for k,t in enumerate(types)],flush=True)

class Form:
    def __init__(self):self.n=1;self.cs=[[1]];self.oc={};self.dc={}
    def new(self):self.n+=1;return self.n
    def add(self,*l):
        s=set(l)-{-1}
        if 1 in s or any(-i in s for i in s):return
        self.cs.append(sorted(s,key=abs))
    def OR(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-i in a for i in a):return 1
        if not a:return -1
        if len(a)==1:return next(iter(a))
        key=tuple(sorted(a))
        if key not in self.oc:
            h=self.oc[key]=self.new()
            self.cs.append([-h,*key]);self.cs.extend([h,-i] for i in key)
        return self.oc[key]
    def AND(self,*ls):return -self.OR(*(-a for a in ls))
    def ge(self,ls,k):
        ls=tuple(sorted(ls));k-=ls.count(1);ls=tuple(v for v in ls if abs(v)>1)
        if k<=0:return 1
        if k>len(ls):return -1
        if k==1:return self.OR(*ls)
        if k==len(ls):return self.AND(*ls)
        key=ls,k
        if key not in self.dc:self.dc[key]=self.OR(self.ge(ls[:-1],k),self.AND(ls[-1],self.ge(ls[:-1],k-1)))
        return self.dc[key]
    def cap(self,ls,k,gate=1):
        a=list(ls);k-=a.count(1);a=[i for i in a if abs(i)>1]
        if gate==-1 or k>=len(a):return
        if k<0:self.add(-gate);return
        if not k:
            for i in a:self.add(-gate,-i)
            return
        f=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv);self.cs.extend(c if gate==1 else [-gate,*c] for c in f.clauses)
    def x(self,i,j):return self.X[min(i,j),max(i,j)]
    def lex(self,L,R):
        eq=1
        for a,b in zip(L,R):
            if a==b:continue
            self.add(-eq,-a,b);eq=self.AND(eq,-self.AND(a,-b),-self.AND(-a,b))

def build(t,mode):
    f=Form();r=t['r'];eT=66-t['g'].number_of_edges()
    pair=(12,13) if mode=='A5' else (19,20)
    fix={(i,j):(-1 if r[i]>>j&1 else 1) for i,j in TE}
    for i in T:fix[i,v]=-1
    for i in Z:fix[v,i]=-1
    for i in C:fix[v,i]=1
    for a in pair:
        for i in T:fix[i,a]=-1
    fix[pair]=-1
    if mode=='A5':
        for i in Z[1:]:fix[13,i]=1
    f.X={p:fix[p] if p in fix else f.new() for p in E}
    x=f.x
    def inside(S):return [x(i,j) for i,j in combinations(S,2)]
    def clique(k,col,S):
        def go(q,can):
            if len(q)==k:
                f.add(*(col*x(i,j) for i,j in combinations(q,2)));return
            for z,a in enumerate(can):
                if len(q)+len(can)-z<k:break
                go(q+(a,),[b for b in can[z+1:] if col*x(a,b)!=1])
        go((),sorted(S))
    for k in U:
        if k not in pair:
            # No outsider is red to the zero-cross red pair: if it were,
            # it would need at least seven blue neighbours in T, but the
            # 13-vertex peeling bound allows at most five.
            f.add(*(x(i,k) for i in pair))
        for b in t['minbad']:f.add(*(-x(i,k) for i in bits(b)))
    for i in V:f.add(f.ge([x(i,j) for j in V if i!=j],6))
    A=list(T)+list(Z)
    for a in A:
        f.add(f.ge([x(a,b) for b in A if b!=a],5 if mode=='A5' else 6))
    L=inside(A)
    f.add(f.ge(L,58));f.cap(L,61)
    f.cap(inside(U),42)
    # Exact edge excess over 37/38 internal edges is small on the
    # 18-set. The cut between Z and C and the stars of C are disjoint.
    L=[x(i,j) for i,j in E if j>=12 and i!=v and j!=v]
    maxe=90-eT-6
    f.cap(L,maxe)
    f.total={e:f.AND(f.ge(L,e-eT-6),-f.ge(L,e-eT-5)) for e in (90,89,88)}
    for e,h in f.total.items():f.cap(inside(A),e-29,h)
    # A red clique in U leaves a blue clique (for k=3), a singleton-free
    # common neighbourhood (k=4), or a triangle-free graph (k=2).
    # All T incidences are included in these counts.
    for i,j in combinations(U,2):
        if x(i,j)==1:continue
        a=[f.AND(-x(i,k),-x(j,k)) for k in V if k not in (i,j)]
        f.cap(a,12,-x(i,j))
    for q in combinations(U,3):
        h=f.AND(*(-x(i,j) for i,j in combinations(q,2)))
        if h==-1:continue
        common=[f.AND(*(-x(i,k) for i in q)) for k in V if k not in q]
        f.cap(common,5,h)
    clique(5,1,V);clique(6,-1,U)
    # These twin transpositions preserve ALL fixed root incidences.
    groups=([list(Z[1:]),list(C)] if mode=='A5' else [list(Z),[19,20],list(C[2:])])
    groups += [[i for i in T if r[i]==s] for s in sorted(set(r))]
    for G in groups:
        for i,j in zip(G,G[1:]):
            ks=[k for k in V if k not in (i,j)]
            f.lex([x(i,k) for k in ks],[x(j,k) for k in ks])
    return f

def rup(cs,proof,deadline):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        steps=0
        for l in list(proof or [])+['0']:
            if l.startswith('d'):continue
            if steps%512==0 and monotonic()>deadline:return None
            c=list(map(int,l.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-i for i in c])
            if ok:return None
            steps+=1
            if not c:return steps
            ck.add_clause(c)

stop=monotonic()+221
for ix,t in enumerate(types):
    for mi,mode in enumerate(('A5','Cpair')):
        f=build(t,mode)
        # One proof can cover all budgets. If the union proves difficult,
        # reserve time to try each individual budget in the specified order.
        slot=monotonic()+max(0,stop-monotonic())/(10-2*ix-mi)
        anses=[]
        for bi,e in enumerate((None,90,89,88)):
            use=slot if e==88 else monotonic()+max(0,slot-monotonic())*(0.5 if e is None else 0.18)
            extra=[[f.total[e]]] if e else [[*f.total.values()]]
            # The credit root projection gave e(A)<=59 at 88, <=60 at 89.
            with Solver(name='g4',bootstrap_with=f.cs+extra,with_proof=True) as s:
                a=None
                while a is None and monotonic()<use:
                    s.conf_budget(1800);a=s.solve_limited()
                if a is False:
                    k=rup(f.cs+extra,s.get_proof(),stop+9)
                    anses.append((e,'RUP' if k else 'unchecked',k))
                    if e is None and k:break
                elif a is True:
                    m=set(s.get_model())
                    B=[sum(1<<j for j in V if j!=i and f.x(i,j) in m) for i in V]
                    anses.append((e,'unordered',sum(map(int.bit_count,B))//2))
                else:anses.append((e,'UNKNOWN',None))
        print("degree 6, T type",ix,"forced by",mode,anses,flush=True)
```
