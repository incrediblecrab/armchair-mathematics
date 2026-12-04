```python
from itertools import combinations as C
from collections import Counter
from time import monotonic
from random import Random
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start=monotonic()
rng=Random(42217)
V=range(25)
E=list(C(V,2))
I={e:i+1 for i,e in enumerate(E)}
seed=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
sr={e for j,e in enumerate(E) if seed>>j&1}
bad={0,2,4,5,10,14}
steps=((0,5),(1,5),(1,4),(2,4),(2,3))
full=(1<<25)-1
def ix(i,j):return I[min(i,j),max(i,j)]
def bits(S):
    while S:
        b=S&-S;S-=b;yield b.bit_length()-1
def clique(A,S,k):
    if k==1:
        for i in bits(S):yield (i,)
        return
    while S.bit_count()>=k:
        z=S&-S;S-=z;i=z.bit_length()-1
        for q in clique(A,S&A[i],k-1):yield (i,)+q

# All 25 positions are now freely permutable, including the 24 vertices
# left by a deletion. A proof for a fixed inherited order is not reused.
# First generate unordered candidates with a maximum-degree replacement.
ker=[0x55295ebb415c780,0x55295ebbc11c780,0x55295ebbc15c780,
     0x5aa8aaafc156780,0x115295ebba15c680]
E12=list(C(range(12),2))
def graph12(m):
    g=nx.Graph();g.add_nodes_from(range(12))
    g.add_edges_from(e for z,e in enumerate(E12) if m>>z&1)
    return g
reps=[graph12(m) for m in ker]
def degree_key(g):return tuple(sorted(dict(g.degree()).values()))
rkeys=[degree_key(g) for g in reps]
mem={}
def kernel_ok(m):
    if m not in mem:
        g=graph12(m); key=degree_key(g)
        mem[m]=any(key==k and nx.is_isomorphic(g,h) for k,h in zip(rkeys,reps))
    return mem[m]

def invalid(rb,bb):
    out=[]
    for q in clique(rb,full,5):out.append([-I[e] for e in C(q,2)])
    for q in clique(bb,full,6):out.append([I[e] for e in C(q,2)])
    for i,j in E:
        if not rb[i]>>j&1:continue
        X=rb[i]&rb[j]
        if X.bit_count()>=12:
            U=list(bits(X))[:13]
            pre=[-ix(i,j)]+[-ix(v,h) for h in U for v in (i,j)]
            if len(U)==13:
                out.append(pre)
            else:
                es=list(C(U,2))
                m=sum(1<<z for z,(u,v) in enumerate(es) if rb[u]>>v&1)
                if not kernel_ok(m):
                    out.append(pre+[(-ix(u,v) if rb[u]>>v&1 else ix(u,v)) for u,v in es])
        for h in bits(X&~((1<<(j+1))-1)):
            Y=X&rb[h]
            if Y.bit_count()>5:
                out.append([-ix(i,j),-ix(i,h),-ix(j,h)]+
                           [-ix(v,u) for u in list(bits(Y))[:6] for v in (i,j,h)])
    return out

def paths(bb,order):
    adj=[sum(1<<j for j in V if bb[u]>>order[j]&1) for u in order]
    for b in range(1,21):
        for e in bits(adj[b]&((1<<24)-(1<<(b+3)))):
            left=[(a,f) for f in bits(adj[b]&~((1<<(e+1))-1))
                  for a in bits(adj[f]&((1<<b)-1))]
            if not left:continue
            for c in bits(adj[e]&((1<<(e-1))-(1<<(b+1)))):
                for h in bits(adj[c]&((1<<e)-(1<<(c+1)))):
                    for a,f in left:yield tuple(order[v] for v in (a,b,c,h,e,f))

def verify(rb,order):
    red={e for e in E if rb[order[e[0]]]>>order[e[1]]&1}
    K=sum(all(e in red for e in C(q,2)) for q in C(V,5))
    P=sum(not any((q[i],q[j]) in red for i,j in steps) for q in C(V,6))
    assert K==P==0
    m=sum(1<<i for i,e in enumerate(E) if e in red)
    print("25 CERT",hex(m),"all 53130 K5 and 177100 AP6 counts",K,P,
          "red edges",m.bit_count(),"red degrees",[rb[i].bit_count() for i in order],flush=True)

def lt(i,j):return ix(i,j) if i<j else -ix(i,j)
trans=[]
for i,j,k in C(V,3):
    trans.extend(([-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]))
def order_search(rb,bb,cap):
    # If two vertices have identical blue adjacencies to the other 23,
    # their relative order is immaterial. Choose increasing label order.
    base=trans+[[lt(i,j)] for i,j in E if not (bb[i]^bb[j])&~((1<<i)|(1<<j))]
    best=10**9
    with Solver(name='m22',bootstrap_with=base) as s:
        order=list(V)
        for t in range(cap):
            ps=list(paths(bb,order))
            best=min(best,len(ps))
            if not ps:
                verify(rb,order);return "SAT",best
            for q in ps:s.add_clause([-lt(u,v) for u,v in zip(q,q[1:])])
            s.set_phases(list(range(1,301)))
            s.conf_budget(1800)
            ans=s.solve_limited()
            if ans is not True:return str(ans),best
            pos=set(s.get_model())
            order=sorted(V,key=lambda i:sum(lt(h,i) in pos for h in V if h!=i))
    return "incomplete",best

# Small Hamming balls apply only to the 276 NONPIVOT pairs before
# reordering; the 24 incident colours and the order are unrestricted.
def rooted(p,d):
    F=[];nv=300
    row=[ix(p,j) for j in V if j!=p]
    def bound(xs,b,lower=False):
        nonlocal nv
        if lower:xs,b=[-x for x in xs],len(xs)-b
        cc=CardEnc.atmost(lits=xs,bound=b,top_id=nv,encoding=EncType.seqcounter)
        nv=cc.nv;F.extend(cc.clauses)
    bound(row,d);bound(row,d,True)
    for i in V:
        if i!=p:bound([ix(i,h) for h in V if h!=i],d)
    fixed=[e for e in E if p not in e]
    oldsum=sum(e in sr for e in fixed)
    flip=[-I[e] if e in sr else I[e] for e in fixed]
    # Total red edges = d+oldsum + added - removed. Retain the density
    # cut exactly without a 300-input cardinality constraint: bound the
    # number removed conditional on the number added, up to radius eight.
    for name,lits in (('all',flip),('plus',[I[e] for e in fixed if e not in sr]),
                      ('minus',[-I[e] for e in fixed if e in sr])):
        with ITotalizer(lits=lits,ubound=8,top_id=nv) as tot:
            F.extend(tot.cnf.clauses);nv=tot.top_id
            if name=='all':rhs=tot.rhs[:]
            elif name=='plus':plus=tot.rhs[:]
            else:minus=tot.rhs[:]
    for a in range(9):
        maxrm=oldsum+d+a-210
        if maxrm<0:F.append([plus[a]])
        elif maxrm<9:F.append([plus[a],-minus[maxrm]])
    old=list(set(V)-{p})
    baseR=[0]*25
    for i,j in sr:
        if p not in (i,j):baseR[i]|=1<<j;baseR[j]|=1<<i
    baseB=[full^(1<<i)^baseR[i] for i in V]
    keep=full^(1<<p)
    for q in clique(baseR,keep,4):
        F.append([-ix(u,v) for u,v in C(q+(p,),2)])
    for q in clique(baseB,keep,5):
        F.append([ix(u,v) for u,v in C(q+(p,),2)])
    for q in clique(baseB,keep,6):F.append([I[e] for e in C(q,2)])
    return F,rhs

seen=set();stats=Counter(); closest=None;found=False;attempted=0
work=[(p,d) for p in (4,0,10,14,2,5,17,18,3,12,16,24) for d in (18,17)]
for p,d in work:
    if monotonic()-start>242 or found:break
    attempted+=1
    F,rhs=rooted(p,d)
    with Solver(name='m22',bootstrap_with=F) as s:
        for radius,limit in ((0,80),(1,50),(2,50),(4,80),(6,60),(8,60)):
            checked=0
            for t in range(limit):
                if monotonic()-start>245:break
                s.set_phases([I[e] if e in sr else -I[e] for e in E])
                s.conf_budget(2500)
                ans=s.solve_limited(assumptions=[-rhs[radius]])
                if ans is not True:
                    stats[d,radius,str(ans)]+=1
                    break
                pos=set(s.get_model()); rb=[0]*25
                mask=0
                for z,(i,j) in enumerate(E):
                    if z+1 in pos:
                        mask|=1<<z;rb[i]|=1<<j;rb[j]|=1<<i
                assert rb[p].bit_count()==max(x.bit_count() for x in rb)==d
                assert mask.bit_count()>=210
                bb=[full^(1<<i)^r for i,r in enumerate(rb)]
                cuts=invalid(rb,bb)
                if cuts:
                    for c in cuts:s.add_clause(c)
                    continue
                s.add_clause([-(z+1) if mask>>z&1 else z+1 for z in range(300)])
                if mask in seen:continue
                seen.add(mask);checked+=1
                stat,best=order_search(rb,bb,95 if len(seen)<20 else 35)
                stats["order",stat]+=1
                if closest is None or best<closest[0]:
                    closest=(best,p,d,radius,hex(mask))
                    print("unordered survivor; smallest ordered AP count observed",closest,
                          "ordering status",stat,flush=True)
                if stat=="SAT":found=True;break
            if found or monotonic()-start>245:break
    if attempted%4==0:print("pivot branches",attempted,"abstract survivors",len(seen),
                              "elapsed",round(monotonic()-start,1),flush=True)
print("branches",attempted,"distinct unordered-input labelled masks",len(seen),
      "order outcomes",[(str(k),v) for k,v in stats.items() if k[0]=="order"],
      "best",closest,"elapsed",round(monotonic()-start,1),flush=True)
```
