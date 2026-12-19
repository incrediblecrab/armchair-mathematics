```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Cadical195
import networkx as nx

start=monotonic()
V=range(14); X=range(7); Y=range(7,14); N=16383
def mask(v): return sum(1<<i for i in v)
def bits(b):
    while b:
        x=b&-b; yield x.bit_length()-1; b-=x
def reach(rows,root,live):
    seen=todo=1<<root
    while todo:
        b=todo&-todo
        new=rows[b.bit_length()-1]&live&~seen
        todo=(todo^b)|new; seen|=new
    return seen
D=[mask(c) for k in range(4) for c in combinations(V,k)]
assert len(D)==470
E=[(u,v) for u in V for v in V if u!=v]
H=list(product(Y,X)); F=list(product(X,Y))
S1=mask([2,5,12]); S2=mask([5,9,12])
known=((9,3),(10,2))
p=IDPool(); a={e:p.id() for e in E}
cnf=[]
def card(l,k,mode):
    return getattr(CardEnc,mode)(lits=l,bound=k,vpool=p).clauses
for i in V:
    cnf+=card([a[i,j] for j in V if i!=j],4+(i>=7),'equals')
    cnf+=card([a[j,i] for j in V if i!=j],4+(i<7),'equals')
cnf+=card([a[e] for e in F],6,'atmost')
# Cutting either cross block must take at least four vertices.
for s in D:
    if s.bit_count()==3:
        for B in (F,H): cnf.append([a[u,v] for u,v in B if not (s>>u|s>>v)&1])
for u,w in combinations(Y,2):
    for v,z in combinations(X,2):
        cnf.append([-a[u,v],-a[u,z],-a[w,v],-a[w,z]])
for e in known: cnf.append([a[e]])
base=Cadical195(bootstrap_with=cnf)

# Exact fixed-cut assumptions, quotiented by ordinary-label permutations and reversal.
def choices(offset):
    ids=[offset+i for i in (0,1,4,6)]
    for sig in combinations_with_replacement(range(4),4):
        yield (mask(i for i,s in zip(ids,sig) if s&1),
               mask(i for i,s in zip(ids,sig) if s&2))
def swap(m): return ((m&127)<<7)|(m>>7)
def canon(L,T):
    return tuple(tuple(sorted(((L>>i)&1)+2*((T>>i)&1) for i in [b,b+1,b+4,b+6]))
                 for b in (0,7))+((L>>10)&1,(T>>3)&1)
def shapes():
    for (a,b),(c,d),i,j in product(choices(0),choices(7),range(2),range(2)):
        L=a|c|512|(i<<10); T=b|d|1024|(j<<3)
        R=N^(L|S1); U=N^(T|S2)
        if canon(L,T)>canon(swap(U),swap(R)): continue
        yield (L,R,T,U)
def assumptions(shape):
    l,r,t,z=shape
    return [-a[i,j] for i,j in E if (i,j) not in known and
            ((l>>i&r>>j&1) or (t>>i&z>>j&1))]
def check(rows):
    cols=[0]*14
    for i,r in enumerate(rows):
        for j in bits(r): cols[j]|=1<<i
    assert [r.bit_count() for r in rows]==[4]*7+[5]*7
    assert [r.bit_count() for r in cols]==[5]*7+[4]*7
    cuts=set()
    for s in D:
        live=N^s; root=(live&-live).bit_length()-1
        for adj,rev in ((rows,False),(cols,True)):
            b=reach(adj,root,live)
            if b!=live: cuts.add((live^b,b) if rev else (b,live^b))
    G=nx.Graph()
    G.add_edges_from((i,j) for i,j in H if rows[i]>>j&1)
    result=[[a[i,j] for i in bits(l) for j in bits(r)] for l,r in cuts]
    for cyc in nx.cycle_basis(G):
        result.append([-a[max(i,j),min(i,j)] for i,j in zip(cyc,cyc[1:]+cyc[:1])])
    return result

shared=set()
def solve(solver,assume,budget,transfer=()):
    while monotonic()-start<275:
        solver.conf_budget(budget)
        ans=solver.solve_limited(assumptions=assume)
        if ans is not True: return ans,None
        yes=set(x for x in solver.get_model() if x>0)
        rows=[mask(j for j in V if i!=j and a[i,j] in yes) for i in V]
        missing=check(rows)
        if not missing: return True,rows
        for cl in missing:
            key=tuple(sorted(cl))
            solver.add_clause(cl)
            if key not in shared:
                shared.add(key)
                for other in transfer: other.add_clause(cl)
    return None,None

def heavies(rows):
    wit={}
    for u,v in H:
        if not rows[u]>>v&1: continue
        rows[u]^=1<<v
        for s in D:
            if not (s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1:
                wit[u,v]=tuple(bits(s)); break
        rows[u]^=1<<v
    return wit
surv=[]; count=Counter(); peaks={}
for sh in shapes():
    asm=assumptions(sh)
    ans,rows=solve(base,asm,2000)
    count[str(ans)]+=1
    if ans is not False: surv.append((sh,asm))
    if ans is True:
        ell=sum((r>>7).bit_count() for r in rows[:7])
        w=heavies(rows)
        if len(w)>peaks.get(ell,-1):
            peaks[ell]=len(w)
            print("strong forest lower bound",ell,len(w),sh,rows,w,flush=True)
    if monotonic()-start>=135: break
print("BASE distinct canonical representatives processed",dict(count),"remain",len(surv),
      "elapsed",round(monotonic()-start,1),"global valid clauses",len(shared),flush=True)

# For each present non-planted heavy arc, require an ordered cut on this same matrix.
# Inactive arcs need no partition. Include forced absent/active relationships for propagation.
fullcnf=list(cnf)+[list(c) for c in shared]
for e in H:
    if e in known: continue
    u,v=e; g=a[e]
    L=[p.id() for _ in V]; R=[p.id() for _ in V]; S=[p.id() for _ in V]
    fullcnf += [[-g,L[u]],[-g,R[v]]]
    for i in V:
        fullcnf += [[-g,L[i],R[i],S[i]],[-L[i],-R[i]],[-S[i],-R[i]],[-S[i],-L[i]],
                    [-L[i],g],[-R[i],g],[-S[i],g]]
    fullcnf += card(S,3,'atmost')
    for i,j in E:
        if (i,j)!=e: fullcnf.append([-L[i],-R[j],-a[i,j]])
full=Cadical195(bootstrap_with=fullcnf)
# Explore in deterministic balanced order; retain unknowns for a second pass.
import random
random.Random(493).shuffle(surv)
for budget in (300,1500,6500,30000):
    pending=[]; ct=Counter()
    for idx,(sh,ass) in enumerate(surv):
        if monotonic()-start>=274:
            pending.extend(surv[idx:]); break
        ans,rows=solve(full,ass,budget,(base,))
        ct[str(ans)]+=1
        if ans is None: pending.append((sh,ass))
        if ans is True:
            w=heavies(rows); hh=[e for e in H if rows[e[0]]>>e[1]&1]
            assert set(w)==set(hh)
            cert={}
            for u,v in E:
                if not rows[u]>>v&1: continue
                rows[u]^=1<<v
                cert[u,v]=next(tuple(bits(s)) for s in D if not(s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1)
                rows[u]^=1<<v
            print("FULL 470-deletion verified counterexample",rows,cert,flush=True)
            raise SystemExit
    print("ALL-PRIVATE budget",budget,dict(ct),"outstanding",len(pending),
          "elapsed",round(monotonic()-start,1),flush=True)
    surv=pending
    if not surv or monotonic()-start>=274: break
print("remaining shape masks", [s for s,_ in surv[:15]])
```
