```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# The five printed representatives and their transposes recover all seven
# turn-3 survivors. Check this using shore- and mark-preserving tree codes.
seeds = [
    ((3,1,20,12,48,192,128,320,256),6,3),
    ((3,1,2,12,20,160,96,64,384),3,4),
    ((3,1,2,12,20,160,96,64,384),1,1),
    ((3,1,2,20,12,16,160,96,384),4,4),
    ((3,1,2,20,12,16,160,96,384),1,1),
]
def tr(F):
    return tuple(sum(1<<i for i,r in enumerate(F) if r>>j&1) for j in range(9))
def graph(F):
    G=nx.Graph()
    G.add_nodes_from(range(18))
    G.add_edges_from((i,9+j) for i in range(9) for j in range(9) if F[i]>>j&1)
    return G
def key(F,a,b):
    G=graph(F)
    def rooted(v,p):
        return (v//9,int(v in (a,9+b)),tuple(sorted(rooted(w,v) for w in G[v] if w!=p)))
    return tuple(sorted(min(rooted(v,-1) for v in nx.center(G.subgraph(K)))
                        for K in nx.connected_components(G)))
seen=set()
reps=[]
for F,a,b in seeds:
    k,kt=key(F,a,b),key(tr(F),b,a)
    if k not in seen:
        reps.append((F,a,b,1+(kt!=k)))
    seen.update((k,kt))
print("marked types, transpose orbits, multiplicities:",len(seen),len(reps),
      [r[-1] for r in reps],flush=True)
assert len(seen)==7 and sum(r[-1] for r in reps)==7

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z
def subs(m):
    u=m
    while True:
        yield u
        if not u:return
        u=(u-1)&m
pc=int.bit_count

def experiment(F,a,b):
    G=graph(F)
    FT=tr(F)
    base=(F,FT)
    H=tuple(tuple(r|((1<<dest) if i==src else 0) for i,r in enumerate(B))
            for B,src,dest in ((F,a,b),(FT,b,a)))
    demand=[[5-pc(r) for r in B] for B in H]
    nb=[[0]*512 for _ in range(2)]
    degsum=[[0]*512 for _ in range(2)]
    for s in range(2):
        for m in range(1,512):
            i=(m&-m).bit_length()-1
            nb[s][m]=nb[s][m&(m-1)]|base[s][i]
            degsum[s][m]=degsum[s][m&(m-1)]+demand[s][i]

    # Forbid I x Q in a mixed block, where Q contains q3 active and q4
    # inactive lows. Check all capacitated Hall inequalities, grouping
    # selected high lines by membership in I.
    @lru_cache(None)
    def hall(s,I,q3,q4):
        inside=sorted((demand[s][v] for v in bits(I)),reverse=True)
        outside=sorted((demand[s][v] for v in bits(511^I)),reverse=True)
        for i in range(len(inside)+1):
            for j in range(len(outside)+1):
                cap=(q3*min(3,j)+(3-q3)*min(3,i+j)+
                     q4*min(4,j)+(5-q4)*min(4,i+j))
                if sum(inside[:i])+sum(outside[:j])>cap:return False
        return True

    # In a rectangle choose high set I and P low vertices on this shore.
    # Check BASE expansion of every subset of that choice against an
    # upper bound on its neighborhood. The two types of low vertices
    # have respectively 3 and 4 mixed neighbors.
    @lru_cache(None)
    def envelope(s,I,x,c,pa,po,q):
        for Z in subs(I):
            h=pc(nb[s][Z])
            hcap=9-c+int(bool(Z>>x&1))
            for i in range(pa+1):
                for j in range(po+1):
                    size=pc(Z)+i+j
                    if size==0:continue
                    upper=(min(hcap,h+3*i+4*j)+
                           min(8-q,degsum[s][Z]+i))
                    if upper<size+3:return False
        return True

    options={}
    for x in range(9):
        for y in bits(F[x]):
            K=nx.node_connected_component(G,x)
            G.remove_edge(x,9+y)
            Kx=nx.node_connected_component(G,x)
            G.add_edge(x,9+y)
            Ky=K-Kx
            lo=max(4,1+len(Kx)+2*sum(G.degree(v)==1 for v in Kx))
            hi=min(11,14-len(Ky)-2*sum(G.degree(v)==1 for v in Ky))
            dom=defaultdict(set)
            for m in subs(511^H[1][y]):
                I=m|(1<<x)
                hf=nb[0][I]|((1<<b) if I>>a&1 else 0)
                for n in subs(511^hf):
                    J=n|(1<<y)
                    r,c=pc(I),pc(J)
                    for t in range(max(r,lo),min(15-c,hi)+1):
                        p,q=t-r,15-t-c
                        if max(p,q)>8:continue
                        for pa in range(max(0,p-5),min(p,3)+1):
                            po=p-pa
                            if not hall(1,J,pa,po) or not envelope(0,I,x,c,pa,po,q):
                                continue
                            for qa in range(max(0,q-5),min(3-pa,q)+1):
                                qo=q-qa
                                if hall(0,I,qa,qo) and envelope(1,J,y,r,qa,qo,p):
                                    dom[I,pa,po].add((J,qa,qo))
            options[x,y]=dom
    sizes=[sum(map(len,d.values())) for d in options.values()]
    print("compatible profile pairs per old heavy entry:",sizes,flush=True)
    if 0 in sizes:return "individual rectangle impossible"

    pool=IDPool()
    cnf=[]
    def fresh():return pool.id()
    def exact(lits,k):
        if k<0 or k>len(lits):cnf.append([]);return
        if k==0:cnf.extend([[-v] for v in lits]);return
        if k==len(lits):cnf.extend([[v] for v in lits]);return
        cnf.extend(CardEnc.equals(lits,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    X=[[[fresh() for _ in range(8)] for _ in range(9)] for s in range(2)]
    M={}
    for s,mark in enumerate((a,b)):
        for i in range(9):
            exact(X[s][i],demand[s][i])
        for j in range(8):
            exact([r[j] for r in X[s]],3 if j<3 else 4)
        for i in range(9):
            if i==mark:continue
            for j in range(8):
                z=M[s,i,j]=fresh()
                cnf.append([-z,X[s][i][j]])
            exact([M[s,i,j] for j in range(8)],1)
        for j in range(8):
            exact([M[s,i,j] for i in range(9) if i!=mark],1)

    memberships={}
    for (x,y),dom in options.items():
        rv=[[fresh() for _ in range(17)] for s in range(2)]
        memberships[x,y]=rv
        choices=[]
        for s,profiles in enumerate((set(dom),set.union(*dom.values()))):
            choice={z:fresh() for z in sorted(profiles)}
            choices.append(choice)
            exact(list(choice.values()),1)
            pat={m:fresh() for m in range(256)
                 if any(pc(m&7)==u and pc(m>>3)==v for _,u,v in profiles)}
            exact(list(pat.values()),1)
            for m,z in pat.items():
                for j in range(8):
                    cnf.append([-z,rv[s][9+j] if m>>j&1 else -rv[s][9+j]])
            for (mask,act,off),z in choice.items():
                for i in range(9):
                    cnf.append([-z,rv[s][i] if mask>>i&1 else -rv[s][i]])
                cnf.append([-z]+[w for m,w in pat.items() if pc(m&7)==act and pc(m>>3)==off])
        for prof,allowed in dom.items():
            cnf.append([-choices[0][prof]]+[choices[1][v] for v in allowed])
        for s in range(2):
            for i in range(9):
                for j in range(8):
                    cnf.append([-rv[s][i],-rv[1-s][9+j],-X[s][i][j]])
        for i in range(3):cnf.append([-rv[0][9+i],-rv[1][9+i]])
    for e,f in combinations(options,2):
        for s in range(2):
            if e[s]==f[s]:
                cnf.extend([[-i,-j] for i,j in zip(memberships[e][1-s],memberships[f][1-s])])

    print("SAT variables, clauses:",pool.top,len(cnf),flush=True)
    limit=monotonic()+47
    rounds=0
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        while monotonic()<limit:
            timer=Timer(max(.01,limit-monotonic()),solver.interrupt)
            timer.start()
            try:ans=solver.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join()
            if ans is None:return "unknown: solver time limit"
            if not ans:return "UNSAT after %d base-expansion refinement rounds"%rounds
            pos={v for v in solver.get_model() if v>0}
            B=list(F)+[(1<<(9+i)) if i<3 else 0 for i in range(8)]
            potential={}
            for s in range(2):
                for i in range(9):
                    for j in range(8):
                        u,v=(i,9+j) if s==0 else (9+j,i)
                        potential[u,v]=X[s][i][j]
                        if X[s][i][j] in pos:B[u]|=1<<v
            unions=[0]*(1<<17)
            bad=0
            for U in range(1,1<<17):
                bit=U&-U
                N=unions[U]=unions[U^bit]|B[bit.bit_length()-1]
                if pc(U)<=14 and pc(N)<pc(U)+3:
                    solver.add_clause([potential[i,j] for i in bits(U)
                                       for j in bits(((1<<17)-1)^N) if (i,j) in potential])
                    bad+=1
                    if bad==100:break
            if bad:
                rounds+=1
                continue
            perm={a:b}
            for (s,i,j),z in M.items():
                if z in pos:
                    u,v=(i,9+j) if s==0 else (9+j,i)
                    perm[u]=v
            assert len(perm)==len(set(perm.values()))==17
            inv={j:i for i,j in perm.items()}
            rows=B.copy();rows[a]|=1<<b
            D=[sum(1<<inv[j] for j in bits(r) if inv[j]!=i) for i,r in enumerate(rows)]
            V=(1<<17)-1
            Slist=[sum(1<<v for v in c) for d in range(3) for c in combinations(range(17),d)]
            def reach(u,S):
                L=front=1<<u
                while front:
                    z=0
                    for i in bits(front):z|=D[i]
                    front=z&~(L|S)
                    L|=front
                return L
            for S in Slist:
                assert all(reach(u,S)==(V^S) for u in bits(V^S))
            cuts=[]
            for u,old in enumerate(D):
                for v in bits(old):
                    D[u]=old^(1<<v)
                    S,L=next((S,L) for S in Slist if not S&((1<<u)|(1<<v))
                             and not (L:=reach(u,S))&(1<<v))
                    cuts.append((u,v,S,L))
                    D[u]=old
            deg=Counter((pc(D[i]),sum(r>>i&1 for r in D)) for i in range(17))
            print("CERTIFICATE base row masks:",B,"row-to-column matching:",[perm[i] for i in range(17)])
            print("digraph outmasks:",D,"(out,in) multiplicities:",dict(deg))
            print("strong deletion sets:",len(Slist),"arc cuts (tail,head,S-mask,L-mask):",cuts,flush=True)
            assert (3,3) not in deg and len(cuts)==60
            return "certified counterexample"
    return "unknown: refinement time limit"

for F,a,b,mult in reps:
    print("F, marks, multiplicity:",F,a,b,mult,flush=True)
    print("result:",experiment(F,a,b),flush=True)
```
