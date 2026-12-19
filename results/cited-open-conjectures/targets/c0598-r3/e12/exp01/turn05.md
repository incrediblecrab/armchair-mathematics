```python
from itertools import combinations
from collections import Counter
import time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# All profiles, including ones with a radius-two center. At b=6 every
# A-vertex has just its one private outside neighbor and no shore edges.
def bits(m):
    while m:
        l=m & -m
        yield l.bit_length()-1
        m-=l

def test(a,F,seconds):
    stop=time.monotonic()+seconds
    n=24; d=a+6; ALL=(1<<n)-1; O=ALL^((1<<d)-1)
    V=IDPool(); s=Solver(name='cadical195')
    E=[[0]*n for _ in range(n)]; fix={}
    for u,v in combinations(range(n),2):
        x=V.id(); E[u][v]=E[v][u]=x
        if v<d: val=u<a<=v or u>=a and F.has_edge(u-a,v-a)
        elif u<d and v<2*d: val=v==d+u
        elif u<a: val=False
        else:continue
        fix[x]=val;s.add_clause([x if val else -x])
    def clause(ls):
        c=[]
        for l in ls:
            f=fix.get(abs(l))
            if f is None:c.append(l)
            elif f==(l>0):return
        s.add_clause(c)
    def bound(ls,k):
        if k<0:s.add_clause([])
        elif k<len(ls):
            for c in CardEnc.atmost(ls,k,vpool=V,encoding=EncType.seqcounter).clauses:s.add_clause(c)
    for u in range(n):
        xs=[x for x in E[u] if x]
        bound([x for x in xs if x not in fix],7-sum(fix.get(x,False) for x in xs))
    B=range(a,d)
    for u in range(2*d,n):
        clause([E[i][u] for i in B])
    for u in range(2*d,n-1):
        prefix=[]
        for i in reversed(B):
            x,y=E[i][u],E[i][u+1]
            clause(prefix+[-x,y])
            q=V.id();clause([-q,x,y]);clause([-q,-x,-y]);prefix.append(q)
    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        f=fix.get(E[u][v])
        if f is False:continue
        M=yes if f else opt
        M[u]|=1<<v;M[v]|=1<<u
    IJ=list(combinations(range(6),2))
    def cut(p):
        clause([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in IJ])
    def seed(p,free,spare):
        if len(p)==6:
            if p[0]<p[-1]:cut(p)
            return
        u=p[-1]
        for v in bits(free&(yes[u]|(opt[u] if spare else 0))):
            seed(p+(v,),free&~(yes[u]|1<<v),spare and (yes[u]>>v&1))
    for u in range(n):seed((u,),ALL^(1<<u),1)
    # Nonadjacent private reps of nonadjacent same-shore anchors must
    # have identical adjacency to every other private rep. The common
    # opposite anchor of the underlying P5 can be chosen not to own it.
    for i,j in combinations(range(d),2):
        if fix[E[i][j]]:continue
        for k in range(d):
            if k in (i,j):continue
            x,y,z=E[d+i][d+j],E[d+i][d+k],E[d+j][d+k]
            clause([x,-y,z]);clause([x,y,-z])

    marks={};neighbors={}
    for b in B:
        allowed=[u for u in range(d+a,n) if u!=d+b]
        M=marks[b]={u:V.id() for u in allowed}
        for u in allowed:clause([-M[u],-E[b][u]])
        s.add_clause(list(M.values()));bound(list(M.values()),6)
        for u in allowed:
            N=neighbors[b,u]={}
            for v in allowed:
                if u==v:continue
                z=V.id();N[v]=z;x=E[u][v]
                clause([-z,M[v]]);clause([-z,x]);clause([z,-M[v],-x])
            for v in N:clause([-M[u]]+[z for w,z in N.items() if w!=v])

    visits=0
    def finish(status,extra=None):
        s.delete();return status,visits,extra
    while time.monotonic()<stop:
        s.conf_budget(500)
        ans=s.solve_limited()
        if ans is None:continue
        if not ans:return finish('UNSAT')
        model=s.get_model();visits+=1
        g=[sum(1<<v for v,x in enumerate(row) if x and model[x-1]>0) for row in E]
        bad=0
        def path(p,free):
            nonlocal bad
            if len(p)==6:
                if p[0]<p[-1]:cut(p);bad+=1
                return
            u=p[-1]
            for v in bits(free&g[u]):
                if bad>=220:return
                path(p+(v,),free&~g[u])
        for u in range(n):
            if bad>=220:break
            path((u,),ALL^(1<<u))
        I={b:[u for u,m in M.items() if model[m-1]>0] for b,M in marks.items()}
        for b,sel in I.items():
            for u in sel:
                K=[v for v in sel if g[u]>>v&1]
                if all(g[v]>>w&1 for v,w in combinations(K,2)):
                    clause([-marks[b][u]]+[z for w,z in neighbors[b,u].items() if w not in K]
                           +[-E[v][w] for v,w in combinations(K,2)])
                    bad+=1
        root=I[a][0]; reach=1<<root;todo=reach
        while todo:
            z=todo&-todo;todo-=z; new=g[z.bit_length()-1]&O&~reach;reach|=new;todo|=new
        cross=[E[u][v] for u in bits(reach) for v in bits(O^reach)]
        for b,sel in I.items():
            for u in sel:
                if not(reach>>u&1):
                    clause([-marks[a][root],-marks[b][u]]+cross);bad+=1
        if not bad:return finish('completion',(g,I))
    return finish('timeout')

atlas=nx.graph_atlas_g()
start=time.monotonic()
for a,allow in [(3,90),(2,178)]:
    end=time.monotonic()+allow
    Fs=[f for f in atlas if len(f)==6 and max(dict(f.degree()).values())<=6-a
        and 2*f.number_of_edges()<=8*(a+6)-12*a-24]
    Fs.sort(key=lambda f:(-len(f.edges),nx.to_graph6_bytes(f,header=False)))
    # Carry forward only the ten profiles actually excluded on turn 4.
    old={0,len(Fs)-1,len(Fs)//2,1,2,3,4,5,6,7}
    remaining=[j for j in range(len(Fs)) if j not in old]
    counts=Counter({'earlier UNSAT':len(old)}); visits=0; unresolved=[]
    for ix,j in enumerate(remaining):
        secs=max(.4,min(9,(end-time.monotonic())/(len(remaining)-ix)*1.65))
        if time.monotonic()>=end:
            unresolved.extend(remaining[ix:]);break
        out,m,extra=test(a,Fs[j],secs)
        counts[out]+=1;visits+=m
        if out!='UNSAT':unresolved.append(j)
        if extra is not None:print('graph and witnesses',a,j,extra,flush=True)
    print('shores',(a,6),'profiles',len(Fs),'status',dict(counts),'model visits',visits,
          'not excluded (indices, graph6)',[(j,nx.to_graph6_bytes(Fs[j],header=False).strip().decode()) for j in unresolved],
          'cumulative seconds',round(time.monotonic()-start,1),flush=True)
```
