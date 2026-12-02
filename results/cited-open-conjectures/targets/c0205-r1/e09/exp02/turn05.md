```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

V, X, Y = range(14), range(6), range(6,14)
ALL = (1<<14)-1
def mask(it): return sum(1<<i for i in it)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def arc(i,j): return 1+14*i+j
SURV=[ALL^mask(s) for k in range(3) for s in combinations(V,k)]
def reps(n):
    rr={}; ww=Counter()
    for v in X:
        for u in Y:
            for a in combinations([i for i in Y if i!=u],n-1):
                l=mask((u,*a))
                for ss in combinations([i for i in V if i!=v and not l>>i&1],2):
                    s=mask(ss)
                    r=tuple(3 if i in (v,u) else 2 if s>>i&1 else 1 if l>>i&1 else 0 for i in V)
                    key=(tuple(sorted((r[i],r[i+6]) for i in range(3))),
                         tuple(sorted(r[3:6])),tuple(sorted(r[9:])))
                    rr.setdefault(key,(u,v,l,s)); ww[key]+=1
    return [(rr[k],ww[k]) for k in sorted(rr)]
def reach(A,m,i):
    vis=q=1<<i
    while q:
        b=q&-q; q^=b
        add=A[b.bit_length()-1]&m&~vis
        vis|=add; q|=add
    return vis
def badcuts(A):
    B=[mask(i for i in V if A[i]>>j&1) for j in V]
    bad=set()
    for m in SURV:
        i=(m&-m).bit_length()-1
        for rev,H in enumerate((A,B)):
            l=reach(H,m,i)
            if l!=m: bad.add((m^l,l) if rev else (l,m^l))
    return sorted(bad)
def certs(A,heavy=True):
    out={}
    for i in Y if heavy else V:
        for j in bits(A[i]&(63 if heavy else ALL)):
            B=A.copy(); B[i]^=1<<j
            for m in SURV:
                if not(m>>i&1 and m>>j&1): continue
                l=reach(B,m,i)
                if not l>>j&1:
                    out[i,j]=(l,ALL^m)
                    break
    return out
def margins(rep):
    u,v,l,s=rep
    d={(i,j):-1 for i in V for j in V}
    for i in V: d[i,i]=0
    for i in X:
        for j in Y: d[i,j]=int(i<3 and i+6==j)
        if i!=v: d[i,v]=1
    for i in Y: d[i,v]=int(i==u)
    for i in bits(l):
        for j in bits(ALL^(l|s)): d[i,j]=int((i,j)==(u,v))
    rows=[3 if i in X else 4 for i in V]
    cols=[(6 if j==v else 4) if j in X else 3 for j in V]
    rr=[rows[i]-sum(d[i,j]==1 for j in V) for i in V]
    cc=[cols[j]-sum(d[i,j]==1 for i in V) for j in V]
    if min(rr+cc)<0: return None
    assert sum(rr)==sum(cc)
    H=nx.DiGraph()
    for i in V:
        H.add_edge(28,i,capacity=rr[i]); H.add_edge(14+i,29,capacity=cc[i])
    free=[(i,j) for (i,j),val in d.items() if val<0]
    for i,j in free: H.add_edge(i,14+j,capacity=1)
    f,flow=nx.maximum_flow(H,28,29)
    if f<sum(rr):
        c,(T,_) = nx.minimum_cut(H,28,29)
        assert c==f==sum(a['capacity'] for i,j,a in H.edges(data=True) if i in T and j not in T)
        return None
    A=[mask(j for j in V if d[i,j]==1 or (d[i,j]<0 and flow[i][14+j])) for i in V]
    assert [a.bit_count() for a in A]==rows and [sum(a>>j&1 for a in A) for j in V]==cols
    # Differences between feasible integral flows decompose into alternating cycles.
    H=nx.DiGraph(); H.add_nodes_from(range(28))
    for i,j in free:
        a,b=i,14+j
        if A[i]>>j&1: a,b=b,a
        H.add_edge(a,b)
    comp={v:k for k,C in enumerate(nx.strongly_connected_components(H)) for v in C}
    for i,j in free:
        if comp[i]!=comp[14+j]: d[i,j]=A[i]>>j&1
    return d,A,rows,cols
def formula(rep,d,rows,cols,ng):
    p=IDPool(start_from=197)
    F=[[arc(i,j) if val else -arc(i,j)] for (i,j),val in d.items() if val>=0]
    def margin(es,k):
        free=[arc(*e) for e in es if d[e]<0]
        n=k-sum(d[e]==1 for e in es)
        assert 0<=n<=len(free)
        if free: F.extend(CardEnc.equals(free,n,vpool=p).clauses)
    for i in V: margin([(i,j) for j in V],rows[i])
    for j in V: margin([(i,j) for i in V],cols[j])
    E=[(i,j) for i in Y for j in X if j!=rep[1] and d[i,j]!=0]
    prev=None
    for g in range(ng):
        if not E:
            F.append([]); break
        L,R,S=([p.id() for _ in V] for a in range(3))
        for i in V:
            F.extend([[L[i],R[i],S[i]],[-L[i],-R[i]],[-L[i],-S[i]],[-R[i],-S[i]]])
        F.extend(CardEnc.equals(S,2,vpool=p).clauses)
        sel={e:p.id() for e in E}
        F.extend(CardEnc.equals(list(sel.values()),1,vpool=p).clauses)
        earlier=[]
        for (i,j),q in sel.items():
            F.extend([[-q,L[i]],[-q,R[j]],[-q,arc(i,j)]])
            if prev is not None:
                F.append([-q]+earlier); earlier=earlier+[prev[i,j]]
        for (i,j),val in d.items():
            if val!=0:
                F.append([-L[i],-R[j]]+([-arc(i,j)] if val<0 else [])+([sel[i,j]] if (i,j) in sel else []))
        prev=sel
    return F
def solve(F,D,learn):
    with Solver(name='cadical195',bootstrap_with=F+learn) as sol:
        while True:
            sol.conf_budget(600000)
            sat=sol.solve_limited()
            if sat is None: return "unknown"
            if not sat: return None
            pos={i for i in sol.get_model() if 0<i<=196}
            A=[mask(j for j in V if arc(i,j) in pos) for i in V]
            bad=badcuts(A)
            if not bad: return A
            for l,r in bad:
                cl=[arc(i,j) for i in bits(l) for j in bits(r) if D[i,j]!=0]
                learn.append(cl); sol.add_clause(cl)

refs=[]; reasons=Counter()
def classify(rep,ident):
    b=margins(rep)
    if b is None:
        reasons["flow"]+=1; return -1
    d,A,row,col=b
    union=[mask(j for j in V if d[i,j]!=0) for i in V]
    if badcuts(union):
        reasons["union cut"]+=1; return -1
    best=-1 if badcuts(A) else len(certs(A))-1
    learn=[]
    while best<10:
        score=best+1
        F=formula(rep,d,row,col,score)
        A=solve(F,d,learn)
        if A=="unknown":
            print("UNKNOWN",ident,rep,"goal",score,flush=True)
            return -9
        if A is None:
            refs.append((ident,F+learn))
            reasons["SAT refutation"]+=1
            return best
        c=certs(A)
        assert (rep[0],rep[1]) in c and len(c)-1>=score
        assert sum((a&63).bit_count() for a in A[6:])==11
        best=len(c)-1
        if best>1: print("NEW ATTAINER",rep,best,A,c,flush=True)
    return best

start=monotonic()
audit=sha256()
for n in (4,3,5,6,7,8):
    roots=reps(n); hist=Counter(); weights=Counter(); values=[]
    for k,(rep,wt) in enumerate(roots):
        score=classify(rep,(n,k)); values.append(score)
        hist[score]+=1; weights[score]+=wt
        audit.update(f"{n}:{k}:{wt}:{score}\n".encode())
    def bitmap(t):
        return bytes(sum(1<<j for j,s in enumerate(values[i:i+8]) if s>=t)
                     for i in range(0,len(values),8)).hex()
    print("SIZE",n,"score:(orbits,labelled)",{i:(hist[i],weights[i]) for i in sorted(hist)},
          "strong and extra-critical bitmaps",bitmap(0),bitmap(1),"seconds",round(monotonic()-start,1),flush=True)
print("classification",dict(reasons),"digest",audit.hexdigest(),flush=True)

A=[74,137,266,37,42,14,3600,13568,13440,2136,2640,8229,549,4496]
assert not badcuts(A)
C=certs(A,False)
print("INDEPENDENT ATTAINER CHECK",len(SURV),"strong deletion tests;",
      len(C),"critical of",sum(a.bit_count() for a in A),"heavy cuts",certs(A),flush=True)
G=nx.DiGraph([(i,j) for i in V for j in bits(A[i])])
for i,j in sorted(set(G.edges())-C.keys()):
    G.remove_edge(i,j)
    P=list(nx.node_disjoint_paths(G,i,j,cutoff=3))
    interior=[v for p in P for v in p[1:-1]]
    assert len(P)==3 and len(set(interior))==len(interior)
    print("BYPASS",i,j,[p[1:-1] for p in P])
    G.add_edge(i,j)

# Replay each propositional upper bound in a different solver, then check
# every proof addition by reverse unit propagation in a third solver.
proofhash=sha256(); checked=adds=0; failures=[]
for ident,F in refs:
    if monotonic()-start>264: break
    with Solver(name='g3',bootstrap_with=F,with_proof=True) as prover:
        prover.conf_budget(150000)
        sat=prover.solve_limited()
        if sat is not False:
            failures.append((ident,'solver',sat)); continue
        proof=prover.get_proof() or []
    proof=[p for p in proof if not p.startswith('d')]
    if not proof or proof[-1].strip()!='0': proof.append('0')
    valid=True
    with Solver(name='m22',bootstrap_with=F) as check:
        for line in proof:
            cl=[int(i) for i in line.split()[:-1]]
            if check.propagate(assumptions=[-i for i in cl])[0]:
                valid=False; break
            check.add_clause(cl)
    if not valid:
        failures.append((ident,'non-RUP')); continue
    checked+=1; adds+=len(proof)
    proofhash.update((str(ident)+'\n'+'\n'.join(proof)+'\n').encode())
print("RUP refutations checked",checked,"of",len(refs),"additions",adds,
      "failures",failures,"digest",proofhash.hexdigest(),"seconds",round(monotonic()-start,1),flush=True)
```
