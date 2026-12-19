```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V = tuple(range(8))
pairs = [(u,v) for u in V for v in V if u != v]
x = {e:i+1 for i,e in enumerate(pairs)}
T, H = set(range(3)), set(range(3,6))
ports = [(j,j+3) for j in range(3)]

# Profile 0 = high out only, 1 = high in only, 2 = high both.
# Quotient only by actual symmetries of the interface, including reversal.
perms = [tuple(p)+tuple(j+3 for j in p)+z
         for p in permutations(range(3)) for z in [(6,7),(7,6)]]
rev = (3,4,5,0,1,2,6,7)
profiles = []
for a in product(range(3), repeat=8):
    R = {i for i in V if a[i] != 1}
    C = {i for i in V if a[i] != 0}
    r,s = len(R),len(C)
    # Per block: h <= r+s-1 by the quoted heavy forest theorem;
    # 24+max(r,s) <= |A|/blocks = 48-3(r+s)+h-q.
    qmax = 23-2*(r+s)-max(r,s)
    X,Y = set(V)-R,set(V)-C
    qfix = sum(u in X and v in Y for u,v in ports)
    if qfix > qmax:
        continue
    qrow = sum(max(0,3-(u in T)-len(C-{u})) for u in X)
    qcol = sum(max(0,3-(v in H)-len(R-{v})) for v in Y)
    if qfix+max(qrow,qcol) > qmax:
        continue
    ar = tuple((1,0,2)[a[i]] for i in rev)
    if any(tuple(b[i] for i in perm)<a for b in (a,ar) for perm in perms):
        continue
    profiles.append(a)
print("necessary degree profiles, modulo symmetry:",len(profiles),flush=True)

# Every subset of one block needs at least three external neighbors in
# each direction. These cuts are valid for either necklace length.
local = []
for mask in range(1,256):
    U = {i for i in V if mask>>i&1}
    for incoming,P in [(False,T),(True,H)]:
        k = 2-len(U&P)
        if k<0: continue
        for S in combinations(sorted(set(V)-U),k):
            W = set(V)-U-set(S)
            local.append([x[v,u] if incoming else x[u,v] for u in U for v in W])

def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask ^= b

def reach(start, live, adj):
    seen = front = 1<<start
    while front:
        nxt=0
        for i in bits(front): nxt |= adj[i]
        front=nxt & live & ~seen
        seen |= front
    return seen

def graph_data(m):
    n=8*m
    E=[(8*i+u,8*i+v,x[u,v]) for i in range(m) for u,v in pairs]
    E += [(8*i+j,8*((i+1)%m)+j+3,0) for i in range(m) for j in range(3)]
    sets=[S for k in range(3) for S in combinations(range(n),k)]
    return n,E,[(S,((1<<n)-1)^sum(1<<j for j in S)) for S in sets]

def build(a,m,data):
    n,E,_=data
    pool=IDPool(start_from=57)
    F=list(local)
    R={i for i in V if a[i]!=1}
    C={i for i in V if a[i]!=0}
    def atmost(ls,k):
        if k<0: F.append([])
        elif k<len(ls):
            F.extend(CardEnc.atmost(ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in V:
        for d,high,external in [([x[i,j] for j in V if j!=i],i in R,i in T),
                                 ([x[j,i] for j in V if j!=i],i in C,i in H)]:
            k=3+int(high)-int(external)
            F.extend(list(c) for c in combinations(d,8-k))
            if not high:
                F.extend([-v for v in c] for c in combinations(d,k+1))
    heavy=[(u,v) for u,v in pairs if u in R and v in C]
    light=[(u,v) for u,v in pairs if u not in R and v not in C]
    rs=len(R)+len(C)
    hf=sum(u in R and v in C for u,v in ports)
    qf=sum(u not in R and v not in C for u,v in ports)
    atmost([x[e] for e in heavy],rs-1-hf)
    atmost([x[e] for e in light],23-2*rs-max(len(R),len(C))-qf)
    for u,v in heavy:
        # A separate full-necklace partition for deleting just (0,u)->(0,v).
        U=[pool.id() for _ in range(n)]
        W=[pool.id() for _ in range(n)]
        S=[pool.id() for _ in range(n)]
        for i in range(n):
            F.extend(([U[i],W[i],S[i]],[-U[i],-W[i]],[-U[i],-S[i]],[-W[i],-S[i]]))
        atmost(S,2)
        F.extend(([-x[u,v],U[u]],[-x[u,v],W[v]]))
        for i,j,var in E:
            if (i,j)!=(u,v):
                F.append([-U[i],-W[j]]+([-var] if var else []))
    return Solver(name="m22",bootstrap_with=F)

def verify(m,data,model):
    n,E,sets=data
    pos=set(z for z in model if z>0)
    A=[(i,j) for i,j,t in E if t==0 or t in pos]
    adj=[0]*n
    back=[0]*n
    for i,j in A:
        adj[i]|=1<<j
        back[j]|=1<<i
    failed=0
    cuts=set()
    for S,live in sets:
        root=(live&-live).bit_length()-1
        U=reach(root,live,adj)
        if U==live:
            W=reach(root,live,back)
            if W==live: continue
            U=live^W
        W=live^U
        failed+=1
        # Shrink to a sink SCC, preserving validity and tightening the cut.
        while True:
            i=(U&-U).bit_length()-1
            L=reach(i,U,adj)
            comp=L & reach(i,U,back)
            if L==comp:
                U=comp
                break
            U=L^comp
        W=live^U
        clause={t for i,j,t in E if (U>>i)&1 and (W>>j)&1}
        assert 0 not in clause and not (clause & pos)
        cuts.add(tuple(sorted(clause)))
    if not failed:
        assert all(min(adj[i].bit_count(),back[i].bit_count())>=3 and
                   max(adj[i].bit_count(),back[i].bit_count())>=4 for i in range(n))
        cert=[]
        for i,j in A:
            adj[i]^=1<<j
            for S,live in sets:
                if i not in S and j not in S and not (reach(i,live,adj)>>j)&1:
                    cert.append((i,j,S))
                    break
            else:
                raise AssertionError(("noncritical",i,j))
            adj[i]^=1<<j
        print("FOUND blocks",m,"rows",[[v for v in V if v!=u and x[u,v] in pos] for u in V],
              "deletion sets passed",len(sets),"individual witnesses",cert,flush=True)
    return failed,cuts

def run():
    data={m:graph_data(m) for m in (2,3)}
    end=monotonic()+253
    jobs=[(m,i) for i in range(len(profiles)) for m in (2,3)]
    solved=set()
    learned={2:set(),3:set()}
    hist={2:Counter(),3:Counter()}
    budget=700
    while jobs and monotonic()<end:
        unresolved=[]
        for idx,(m,i) in enumerate(jobs):
            if monotonic()>=end:
                unresolved.extend(jobs[idx:])
                break
            with build(profiles[i],m,data[m]) as sat:
                for cl in learned[m]: sat.add_clause(list(cl))
                while monotonic()<end:
                    sat.conf_budget(budget)
                    res=sat.solve_limited()
                    if res is None: break
                    if not res:
                        solved.add((m,i))
                        break
                    failed,cuts=verify(m,data[m],sat.get_model())
                    hist[m][failed]+=1
                    if not failed: return
                    for cl in cuts-learned[m]: sat.add_clause(list(cl))
                    learned[m].update(cuts)
            if (m,i) not in solved: unresolved.append((m,i))
        jobs=unresolved
        print("conflict budget",budget,"UNSAT profile counts",
              [sum(b==m for b,_ in solved) for m in (2,3)],
              "models", [sum(hist[m].values()) for m in (2,3)],
              "best failed-set counts",[min(hist[m],default=None) for m in (2,3)],flush=True)
        budget*=5
    for m in (2,3):
        print("blocks",m,"remaining profiles",["".join(map(str,profiles[i])) for b,i in jobs if b==m],
              "failed vertex-set histogram",sorted(hist[m].items()),"learned cuts",len(learned[m]),flush=True)
run()
```
