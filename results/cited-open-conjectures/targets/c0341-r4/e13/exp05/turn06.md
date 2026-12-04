```python
import itertools as it
import time
from collections import defaultdict, Counter, deque
from fractions import Fraction
from math import gcd, lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.solvers import Solver

start=time.monotonic()
def parent():
    H=nx.cycle_graph(4)
    for i in range(2):
        a,b,y,c,d,z=range(len(H),len(H)+6)
        H.add_nodes_from((a,b,y,c,d,z))
        for u,v,h in [(2+i,a,1),(2+i,b,1),(y,a,1),(y,b,1),(a,b,11),
                      (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,i,7)]:
            nx.add_path(H,[u,*range(len(H),len(H)+h-1),v])
    p=[2,4,*range(10,20),5]
    q=[9,8,*range(29,19,-1),7]
    mp={v:p[(7+t)%13] for t,v in enumerate(q)}
    for v in H:
        if v not in mp: mp[v]=len(H)+len(mp)-13
    G=nx.compose(H,nx.relabel_nodes(H,mp))
    assert (len(G),G.number_of_edges())==(123,143)
    return G

def oddg(G):
    D=[[] for _ in range(2*len(G))]
    for a,b in G.edges():
        for k in (0,1):
            u,v=2*a+k,2*b+1-k
            D[u].append(v); D[v].append(u)
    best=len(D)+1
    for s in range(0,len(D),2):
        seen={s}; layer=[s]
        for d in range(1,best):
            layer=list({v for u in layer for v in D[u]}-seen)
            if s+1 in layer:
                best=d; break
            if not layer: break
            seen.update(layer)
    return None if best>len(D) else best

def cmap(G):
    branch=sorted(u for u in G if G.degree(u)!=2)
    ids={v:13*j+1 for j,v in enumerate(branch)}
    seen=set()
    with Solver(name='g3') as S:
        for u in branch:
            b=list(range(ids[u],ids[u]+13))
            S.add_clause(b)
            for x,y in it.combinations(b,2): S.add_clause([-x,-y])
        S.add_clause([ids[branch[0]]])
        S.add_clause([ids[branch[1]]+j for j in range(7)])
        for u in branch:
            for v in G[u]:
                if (u,v) in seen: continue
                a,b=u,v; L=1
                while G.degree(b)==2:
                    a,b=b,next(w for w in G[b] if w!=a); L+=1
                seen.add((b,a))
                ds=sorted({(2*j-L)%13 for j in range(L+1)})
                for x,y in [(u,b),(b,u)]:
                    for j in range(13):
                        S.add_clause([-ids[x]-j]+[ids[y]+(j+d)%13 for d in ds])
        return S.solve()

def elim(G):
    g=G.copy(); bags=[]
    while g:
        v=min(g,key=lambda x:(g.degree(x),x))
        s=sorted(g[v]); bags.append([v]+s)
        g.add_edges_from(it.combinations(s,2)); g.remove_node(v)
    return bags

def price(G,w,bags):
    ix={b[0]:i for i,b in enumerate(bags)}; pending=defaultdict(list)
    for i,b in enumerate(bags):
        pos={v:j for j,v in enumerate(b)}
        f=sum(1<<j for j,v in enumerate(b) if G.has_edge(b[0],v))
        val=[0]*(1<<len(b))
        for s,t in pending.pop(i,[]):
            proj=[pos[v] for v in s]
            for z in range(len(val)):
                val[z]+=t[sum(((z>>k)&1)<<j for j,k in enumerate(proj))]
        ans=[a if ((2*m)&f) else max(a,w[b[0]]+val[2*m+1]) for m,a in enumerate(val[::2])]
        if len(b)>1: pending[min(ix[v] for v in b[1:])].append((b[1:],ans))
        else:
            assert i==len(bags)-1
            return ans[0]

def frac(G,bags):
    order={b[0]:i for i,b in enumerate(bags)}
    states=[]; starts=[]; N=0
    for b in bags:
        forbid=[(1<<i)|(1<<j) for i in range(len(b)) for j in range(i)
                if G.has_edge(b[i],b[j])]
        st=[z for z in range(1<<len(b)) if not any(z&f==f for f in forbid)]
        starts.append(N); states.append(st); N+=len(st)
    rows=[]; rhs=[]; demand=[]
    def add(expr,t): rows.append(expr); rhs.append(t)
    for i,b in enumerate(bags):
        base=starts[i]; st=states[i]; demand.append(len(rows))
        add([(base+j,1) for j,z in enumerate(st) if z&1]+[(N,-1)],0)
        if len(b)==1:
            add([(base+j,1) for j in range(len(st))],1); continue
        p=min(order[u] for u in b[1:]); assert p>i
        proj=[bags[p].index(u) for u in b[1:]]
        groups=defaultdict(list)
        for j,z in enumerate(st): groups[z>>1].append((base+j,1))
        for j,z in enumerate(states[p]):
            a=sum(((z>>k)&1)<<r for r,k in enumerate(proj))
            groups[a].append((starts[p]+j,-1))
        for group in groups.values(): add(group,0)
    ri=[];ci=[];da=[]
    for i,row in enumerate(rows):
        for j,d in row: ri.append(i);ci.append(j);da.append(d)
    M=coo_matrix((da,(ri,ci)),shape=(len(rows),N+1)).tocsr()
    obj=np.zeros(N+1);obj[-1]=-1
    sol=linprog(obj,A_eq=M,b_eq=rhs,method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    assert sol.success,sol.message
    ub=None
    for lim in (500,10000,1000000):
        xs=[Fraction(float(x)).limit_denominator(lim) for x in sol.x]
        den=lcm(*(x.denominator for x in xs))
        nums=[x.numerator*(den//x.denominator) for x in xs]
        if min(nums)>=0 and all(sum(d*nums[j] for j,d in row)==t*den for row,t in zip(rows,rhs)):
            ub=1/xs[-1]; break
    for lim in (500,10000,1000000):
        ds=[Fraction(abs(float(sol.eqlin.marginals[j]))).limit_denominator(lim) for j in demand]
        den=lcm(*(x.denominator for x in ds)); w=[0]*len(G)
        for b,x in zip(bags,ds): w[b[0]]=x.numerator*(den//x.denominator)
        assert any(w)
        d=gcd(*w); w=[v//d for v in w]; A=price(G,w,bags)
        lb=Fraction(sum(w),A)
        if ub==lb: break
    return ub,lb,w,A

symbols="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
endpoints=[(0,1),(0,3),(0,35),(1,2),(1,67),(2,3),(2,4),(2,5),(3,36),
 (3,37),(4,6),(4,10),(5,6),(5,19),(6,7),(6,8),(7,9),(7,20),(8,9),
 (14,15),(14,74),(15,16),(15,85),(16,74),(36,38),(36,42),(37,38),
 (38,39),(38,40),(39,41),(39,52),(40,41),(68,69),(68,71),(69,70),
 (69,122),(70,71),(70,72),(70,73),(71,91),(71,92),(72,74),(72,75),
 (73,74),(91,93),(91,97),(92,93),(93,94),(93,95),(94,96),(94,107),(95,96)]
E=dict(zip(symbols,endpoints,strict=True))
# Each row: deleted edge, inserted edge, eleven additional edges to stretch.
# In all these witnesses the inserted edge is itself the twelfth stretched edge.
data="""
h 12 30 krzBFLNRUVZ
Z 111 122 gjmr yBFLRTV
A 46 65 cilrE HK OQSY
h 16 34 jkrwyCDOQSY
v 18 86 jpquyBFOQSY
u 10 68 bdirvAEJQTY
a 34 66 frtxzELNRSY
b 34 38 drtxzEMQTWZ
D 57 67 hkryCHIKRTY
y 41 43 jpquvEMNPUY
V 71 108 afruvzEMPTZ
A 48 63 gimrwEOQSVZ
d 6 66 bnrzE LORSVZ
p 2 28 jquvyELRTWX
U 101 120 jpqtvyEMPNY
A 44 67 inosEMOPSVZ
x 18 70 afjrtyEQTWX
i 45 66 ostvAEOQTWX
L 82 85 hjkr yBFR TWX
C 1 58 noszDHIKRTY
K 15 96 hkoszCDGQTY
H 87 96 jn pqyBFIQTY
B 3 53 cnrzF HIKRTY
O 99 117 ceruvzELRSY
D 53 63 pquvzCHIKQTY
B 59 64 cruvzFLRTWZ
x 11 87 jpqtyEONQUWX
g 13 34 emrzEHK OQSY
d 31 62 bnrzEMNPUVZ
o 25 34 jlsyEOQSUWX
q 23 33 lpwzCDOQSY
F 58 65 lpqzBGK MPTY
Z 113 120 ciruvAELRTV
b 32 41 drtxzEMOPSY
i 47 64 gmoswAEQTVZ
O 101 119 bdjruvyEQSY
G 85 117 ilpqACDKQSY
m 9 18 grzBFHIOQSY
a 32 64 fnrwzENQUWX
k 9 11 hjrzBFLRTVZ
f 6 38 aruvzEMPTVZ
K 88 120 afjnrzEGQTY
m 14 33 grwzCDOQSY
H 85 118 afnoszEIKQTY
Q 15 76 aflr zCDMNSY
V 114 119 hkpqzBFLRTZ
i 1 43 ostvAEMQTVZ
k 13 31 hirABFM NPSY
p 0 26 lqwyDOMQSY
L 78 89 hkpqzBFO RSY
t 12 86 pqxzBFOQSVZ
v 5 88 afruyENQSY
x 4 89 afpqtyEQTY
N 100 121 bdlpqzELRSY
h 14 32 ikrABFJM QTY
L 80 87 gim pqAERSWX
N 69 98 afjlryEMPUY
v 4 90 iosuAEJQTY
t 10 88 afosxzENQUY
G 89 93 ehkpqzEIQTY
g 17 30 enrzEMNPWZ S
V 112 121 pq tvzCDLRTZ
U 99 122 hjkruvyENQY
d 9 64 bnrzEMNPUVZ
p 22 32 ilqAEHIMQSY
V 69 110 bdjnzELRTZ
b 30 63 dn rwzEOQSY
k 17 35 hrzBFMO PUWX
s 24 35 elozEHK OQSY
m 12 35 gjryCDJMPTY
g 0 11 imrAEGKLRTY
R 81 86 ilosABFJL TY
R 79 88 hkoszEJKQTY
m 16 31 grzCDMO PSU Y
f 33 65 anrzELNRSVZ
h 0 18 ikrwAENQUY
f 9 41 alrzEMNQSY
S 100 118 pqtvzBFMOPY
Z 115 118 hkrzCDLRTW
I 86 117 hjkrzBFHQTY
I 15 119 cjlryCDHQTY
Q 82 90 cilrAE M O S Y
i 49 62 gmrAEMN PUWX
u 19 87 ipqvAE NQSY
I 74 121 inpqACDHKQTY
K 86 118 hjkoszEGQTY
C 56 66 cruvzDMOPSY
L 68 76 bdgmrzEJRTY
K 74 93 gjmr yCDGQTY
u 12 70 cjrv yCDJQTY
U 96 105 bdruvzEMNPY
G 89 121 ilosABFKQSY
x 5 68 afr tzCDQTWX
q 21 31 ilpABFHKQTY
a 30 62 fruvzEMNPTY
G 87 119 gjmpqAEKQSY
f 31 63 anrwzENQSWX
"""
# Corrections where an eleven-edge string needs a distinguishing short edge.
fix={
("U",101,120):"jpqtvyEMN P Y",
("x",11,87):"jpqtyENQUWX",
("p",2,28):"jquvyELRTWX",
("q",23,33):"lpwzCDOQSY",
("d",31,62):"bnrzEMN P VZ",
("p",0,26):"lqwyDOQSY",
}
# Use the literal edge lists for rows with densely packed/similar symbols.
literal={
("q",23,33):[(4,10),(6,8),(15,85),(36,42),(38,39),(40,41),(71,92),(72,75),(91,93),(93,94),(95,96)],
("d",31,62):[(0,3),(5,19),(7,20),(36,42),(39,52),(70,73),(71,91),(72,74),(92,93),(93,94),(95,96)],
("p",0,26):[(4,10),(7,9),(15,85),(36,38),(38,40),(39,41),(71,92),(72,75),(91,93),(93,94),(95,96)],
("v",5,88):[(0,1),(2,3),(7,20),(14,74),(36,42),(39,52),(71,91),(72,75),(92,93),(93,94),(95,96)],
("x",4,89):[(0,1),(2,3),(6,8),(7,9),(14,15),(36,42),(39,52),(72,75),(91,97),(93,94),(95,96)],
("N",100,121):[(0,3),(1,2),(4,10),(6,8),(7,9),(36,42),(39,52),(70,72),(73,74),(92,93),(94,107)],
("v",4,90):[(3,36),(6,7),(8,9),(14,74),(37,38),(39,52),(69,122),(72,75),(91,97),(93,94),(95,96)],
("V",69,110):[(0,3),(1,2),(3,37),(5,19),(36,42),(39,52),(70,72),(73,74),(91,97),(93,94),(95,96)],
("b",30,63):[(1,2),(5,19),(7,20),(15,85),(36,42),(39,52),(71,92),(72,75),(91,93),(93,94),(95,96)],
("m",16,31):[(2,4),(7,20),(36,42),(38,40),(39,41),(70,73),(71,92),(72,74),(91,93),(92,93),(94,107)],
("h",0,18):[(3,36),(4,6),(7,20),(15,85),(37,38),(39,52),(71,91),(72,75),(92,93),(93,94),(95,96)],
("f",9,41):[(0,1),(4,10),(7,20),(36,42),(39,52),(70,73),(71,91),(72,75),(91,93),(93,94),(95,96)],
("Z",115,118):[(2,5),(4,6),(7,20),(36,42),(38,40),(39,41),(70,72),(73,74),(91,97),(93,94),(115,118)],
("Q",82,90):[(0,35),(3,36),(4,10),(7,20),(37,38),(39,52),(70,73),(71,92),(91,93),(94,107),(72,74)],
("u",19,87):[(3,36),(6,8),(7,9),(15,16),(37,38),(39,52),(71,91),(72,75),(91,93),(93,94),(95,96)],
("g",17,30):[(1,67),(5,19),(7,20),(36,42),(39,52),(70,73),(71,91),(72,74),(92,93),(93,95),(94,96)],
("u",12,70):[(0,35),(3,37),(7,20),(15,16),(36,38),(38,40),(39,41),(69,122),(72,75),(91,97),(94,107)],
}
literal["Z",115,118][-1]=(93,95) if False else (95,96)
# Correct this particular deleted-edge row from the printed witness:
literal["Z",115,118]=[(2,5),(3,37),(4,6),(7,20),(36,42),(38,40),(39,41),(70,72),(73,74),(91,97),(93,94)]
literal["Q",82,90]=[(0,35),(3,36),(4,10),(7,20),(37,38),(39,52),(70,73),(71,92),(91,93),(93,94),(95,96)]

P=parent()
dist=Counter(); margins=Counter(); residual=Counter(); errors=[]; mapped=0
best=Fraction(0); bestold=Fraction(0)
for i,line in enumerate(data.strip().splitlines()):
    k,u,v,*text=line.split(); u=int(u);v=int(v); key=(k,u,v)
    F=tuple(sorted(literal.get(key,[E[t] for t in ''.join(fix.get(key,''.join(text)).split())])+[(u,v)]))
    G=P.copy(); G.remove_edge(*E[k]); G.add_edge(u,v)
    if len(set(F))!=12 or len(F)!=12 or not all(G.has_edge(*e) for e in F):
        errors.append((key,'encoding')); continue
    L=G.copy(); R=G.copy(); R.remove_edges_from(F)
    for a,b in F:
        h=len(L); L.remove_edge(a,b); nx.add_path(L,[a,h,h+1,b])
    og=oddg(L); rg=oddg(R)
    if og!=15 or rg is None or rg<=13:
        errors.append((key,og,rg)); continue
    assert (len(L),L.number_of_edges())==(147,167) and nx.check_planarity(L)[0]
    ismap=cmap(L); mapped+=ismap
    residual[rg]+=1
    B=elim(G); BL=elim(L)
    assert price(G,[1]*123,B)==56
    ub,lb,w,A=frac(L,BL)
    old=w[:123]; Ao=price(G,old,B); W=sum(old); C=sum(min(old[a],old[b]) for a,b in F)
    we=old+[x for a,b in F for x in [min(old[a],old[b])]*2]
    assert price(L,we,BL)==Ao+C and sum(we)==W+2*C
    projected=Fraction(W+2*C,Ao+C)
    margins[6*W-13*Ao-C]+=1
    if projected>bestold: bestold=projected
    if ub==lb: dist[str(lb)]+=1
    else: print("non-certified optimum",key,ub,lb,flush=True)
    if lb>best or 6*sum(w)>13*A:
        best=lb
        print("NEW BEST",i,"move",E[k],(u,v),"F",F,"oddg",og,rg,"C13?",ismap,
              "UB/LB",ub,lb,"old W,A,C,margin",W,Ao,C,6*W-13*Ao-C,
              "expanded W,A",sum(w),A,"nonzero weights",[(j,x) for j,x in enumerate(w) if x],
              flush=True)
    if i%20==19: print("progress",i+1,sorted(dist.items()),"seconds",round(time.monotonic()-start,1),flush=True)
print("DONE exact optimum histogram",sorted(dist.items()),"mapped",mapped,"residual oddg",dict(residual),
      "projected margins",dict(margins),"max projected ratio",bestold,"rows needing retranscription",errors,flush=True)
```
