```python
import hashlib, itertools as it, json, time
from collections import Counter
import networkx as nx
import pysat
from pysat.solvers import Glucose4, Minisat22

start = time.monotonic()
J = [tuple(i for i in range(8) if u >> i & 1) for u in range(256)]

def forests():
    types = {}
    for n in range(1, 14):
        T = {}
        for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            z = nx.single_source_shortest_path_length(g, 0)
            for f in (0, 1):
                X, Y = [sorted(v for v in g if (z[v]+f)%2 == p) for p in (0,1)]
                if len(X)>7 or len(Y)>8: continue
                def rooted(v,p):
                    return str((z[v]+f)%2)+"("+''.join(sorted(rooted(w,v) for w in g[v] if w!=p))+")"
                key = min(rooted(v,-1) for v in g)
                T.setdefault(key,(len(X),len(Y),tuple(sorted((X.index(x),Y.index(y)) for x in X for y in g[x]))))
        types[n] = [T[k] for k in sorted(T)]
    for a in range(1,6):
        for b in range(a,(15-a)//2+1):
            c=15-a-b
            for i,A in enumerate(types[a]):
                for j,B in enumerate(types[b]):
                    if a==b and j<i: continue
                    for k,C in enumerate(types[c]):
                        if b==c and k<j or A[0]+B[0]+C[0]!=7: continue
                        x=y=0; E=[]
                        for nx_,ny_,e in (A,B,C):
                            E.extend((x+p,y+q) for p,q in e)
                            x+=nx_; y+=ny_
                        yield tuple(sorted(E))

def signature(E,s):
    m=(7,8)[s]; F=(1<<m)-1
    ends=[(e[s],e[1-s]) for e in E]
    H=[sum(1<<j for i,j in ends if i==v) for v in range(m)]
    hn=[0]*(F+1); cuts=[]; ub=0
    for U in range(1,F+1):
        a=U&-U; hn[U]=hn[U^a]|H[a.bit_length()-1]
        b=hn[U].bit_count(); u=len(J[U]); t=4-b; w=m-u-t
        if t<0 or w<0: continue
        # Each row in U needs total oriented outdegree >=5.
        if any(H[i].bit_count()+u-1+t<5 for i in J[U]): continue
        # W has no predecessor in U. Each column needs >=3 internal
        # predecessors; W as a whole needs >=4 external predecessors.
        if w and (m-u-1<3 or t+w<4): continue
        edges=[(k,j) for k,(i,j) in enumerate(ends) if U>>i&1]
        cnt=Counter(j for k,j in edges)
        mask=sum(1<<k for k,j in edges if cnt[j]==1)
        if not mask: continue
        ub|=mask
        for T in it.combinations(J[F^U],t):
            W=F^(U|sum(1<<j for j in T))
            cuts.append((U,W,mask))
    return H,hn,cuts,ub

def make(E,sigs):
    ids=it.count(1); cnf=[]; models=[]
    def var(): return next(ids)
    def atleast(L,k):
        if k>len(L): cnf.append([])
        elif k>0: cnf.extend(it.combinations(L,len(L)-k+1))
    def eq(L,k):
        atleast(L,k); atleast([-a for a in L],len(L)-k)
    marks=[var() for k in E]; ways=[[] for k in E]
    atleast(marks,4)
    for s,(H,hn,cuts,_) in enumerate(sigs):
        m=len(H); A={(i,j):var() for i in range(m) for j in range(m) if i!=j}
        M=[var() for i in range(m)]
        exc=[var() for i in range(m)] if not s else []
        eq(M,4)
        if exc: eq(exc,1)
        for i in range(m):
            eq([A[i,j] for j in range(m) if j!=i]+([-exc[i]] if exc else []),
               5+int(not s)-H[i].bit_count())
            eq([A[j,i] for j in range(m) if j!=i]+[M[i]],4)
        for U,W,mask in cuts:
            z=var()
            for i in J[U]:
                cnf.extend((-z,-A[i,j]) for j in J[W])
            if W:
                # A cut with T as the only possible internal predecessors of W
                # requires >=4-|T| matched endpoints inside W.
                need=hn[U].bit_count()
                if need:
                    for L in it.combinations([M[i] for i in J[W]],len(J[W])-need+1):
                        cnf.append((-z,*L))
            for k in range(12):
                if mask>>k&1: ways[k].append(z)
        models.append((m,A,M,hn))
    for k in range(12): cnf.append([-marks[k]]+ways[k])
    return cnf,models

def violations(models,vals):
    extra=[]
    for m,A,M,hn in models:
        F=(1<<m)-1
        rows=[sum(1<<j for j in range(m) if i!=j and A[i,j] in vals) for i in range(m)]
        cols=[sum(1<<j for j in range(m) if i!=j and A[j,i] in vals) for i in range(m)]
        matched=sum(1<<i for i in range(m) if M[i] in vals)
        O=[0]*(F+1); P=O[:]
        for U in range(1,F+1):
            a=U&-U; i=a.bit_length()-1
            O[U]=O[U^a]|rows[i]; P[U]=P[U^a]|cols[i]
            out=O[U]&(F^U); pred=P[U]&(F^U)
            if out.bit_count()+hn[U].bit_count()<4:
                extra.append([A[i,j] for i in J[U] for j in J[F^(U|out)]])
            if pred.bit_count()+(matched&U).bit_count()<4:
                extra.append([A[i,j] for i in J[F^(U|pred)] for j in J[U]]+
                             [M[j] for j in J[U&~matched]])
    return extra

def refute(cnf,models):
    lazy=0
    while True:
        with Glucose4(bootstrap_with=cnf,with_proof=True) as g:
            if not g.solve():
                proof=g.get_proof() or []
                break
            extra=violations(models,{v for v in g.get_model() if v>0})
            assert extra,"jointly feasible four-mark union"
            cnf.extend(extra); lazy+=len(extra)
    # Check RUP with a separate solver, using only unit propagation, not search.
    # Ignoring deletion records preserves soundness for RUP.
    num=0
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in proof:
            if line.startswith("d"): continue
            L=list(map(int,line.split()))
            assert L.pop()==0
            assert not ck.propagate(assumptions=[-a for a in L])[0], ("non-RUP",L)
            ck.add_clause(L); num+=1
        assert not ck.propagate()[0], "no final unit contradiction"
    return num,lazy,hashlib.sha256('\n'.join(proof).encode()).hexdigest()

stats=Counter(); digest=hashlib.sha256(); proofs=adds=lazies=0
for n,E in enumerate(forests(),1):
    sigs=[signature(E,s) for s in (0,1)]
    ub=(sigs[0][-1]|sigs[1][-1]).bit_count(); stats[ub]+=1
    record=[E,ub]
    if ub>=4:
        cnf,models=make(E,sigs)
        count,lazy,pid=refute(cnf,models)
        record.extend([len(cnf),count,lazy,pid])
        proofs+=1; adds+=count; lazies+=lazy
    digest.update(json.dumps(record,separators=(',',':')).encode()+b'\n')
    if n%1000==0: print("forests",n,"checked proofs",proofs,"seconds",round(time.monotonic()-start,1),flush=True)
print("versions",nx.__version__,pysat.__version__,"forest count",n,
      "elementary-bound histogram",sorted(stats.items()),"four-mark UNSAT proofs",proofs,
      "RUP additions",adds,"lazy connectivity clauses",lazies,"manifest",digest.hexdigest(),
      "seconds",round(time.monotonic()-start,1))
```
