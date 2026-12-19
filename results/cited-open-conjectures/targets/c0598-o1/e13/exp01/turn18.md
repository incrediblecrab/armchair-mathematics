```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Cadical195

# Upper bounds, not exact counts. 0 means unbounded. Only the four
# singleton and six pair cells can contain a robber safe from two square
# cops. Triple and quadruple cells have no upper bounds anywhere in this run.
pairs=list(combinations(range(4),2))
masks=[1<<i for i in range(4)]+[(1<<i)|(1<<j) for i,j in pairs]
cases=[(0,0,0),(0,0,1),(0,3,1),(1,0,1),(1,1,1),(1,3,1)]

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z^=a

def edge(d,i,j):
    return i!=j and bool((i-j)%2 or d&(1 if i%2==0 else 2))

def paths(A):
    def go(v,P,ban):
        if len(P)==6:
            if P[0]<P[-1]: yield P
        else:
            for u in bits(A[v]&~ban):
                yield from go(u,P+(u,),ban|A[v]|(1<<u))
    for v in range(len(A)): yield from go(v,(v,),1<<v)

def solve(rain,d,full,bound,end):
    palette=list(range(1,16 if full else 15))
    cap=dict(zip(masks,bound))
    # A finite cell may be padded by true twins. Closed-neighborhood
    # safety and both players' moves project exactly, including passes.
    # In each unlimited cell mark just one representative. A cop placement
    # is tested only if ALL possible safe robber cells are finite.
    cells={}; ms=[0]*4
    for m in palette:
        k=max(1,cap.get(m,0)); cells[m]=list(range(len(ms),len(ms)+k)); ms += [m]*k
    n=len(ms)
    with Cadical195() as S:
        nv=1; S.add_clause([1]); stat=Counter()
        def var():
            nonlocal nv
            nv+=1
            return nv
        def add(L):
            q=set(L)
            if 1 in q or any(-x in q for x in q): return
            S.add_clause(sorted(q-{-1}))
        E=[[0]*n for _ in ms]
        for j in range(n):
            E[j][j]=-1
            for i in range(j):
                z=(1 if edge(d,i,j) else -1) if j<4 else (
                  (1 if ms[j]>>i&1 else -1) if i<4 else var())
                E[i][j]=E[j][i]=z
        first=[cells[1<<i][0] for i in range(4)]
        if rain:
            for i,j in combinations(first,2): add([E[i][j]])
        C=[];V=[]; om={}
        for c in combinations(range(n),3):
            guard=sum(1<<i for i in c if i<4)
            if guard.bit_count()<2: continue
            free=[m for m in palette if not m&guard]
            if any(not cap.get(m,0) for m in free): continue
            state={}
            for m in free:
                for r in cells[m]:
                    if r in c: continue
                    x=state[r]=var()
                    for i in c: add([-x,-E[i][r]])
            add(state.values())
            if guard.bit_count()==3:
                i=(15^guard).bit_length()-1
                om[i]=len(C)
                # By permuting labels within this cell its first vertex
                # can be taken winning at the square omission, also when
                # there is no rainbow clique.
                add([state[first[i]]])
            C.append(c);V.append(state)
        if not rain and len(om)==4:
            for p in product(*(cells[1<<i] for i in range(4))):
                add([-V[om[i]][p[i]] for i in range(4)]+[-E[u][v] for u,v in combinations(p,2)])
        for i,j in pairs:
            s=[1<<i,1<<j,(1<<i)|(1<<j)]
            if not all(cap.get(m,0) for m in s):continue
            R=sum((cells[m] for m in s),[])
            if len(R)<4:return "unsat",stat
            if len(R)==4:
                for v in R:
                    es=[E[v][u] for u in R if u!=v]
                    for x,y in combinations(es,2):add([x,y])
                    add([-x for x in es])
        stat["placements"]=len(C)
        M=[[] for c in C]
        for i,j in combinations(range(len(C)),2):
            possible=set()
            for p in permutations(C[j]):
                a=[E[u][v] for u,v in zip(C[i],p) if u!=v]
                if -1 in a:continue
                unknown=set(a)-{1}
                assert len(unknown)<=1
                possible.add(next(iter(unknown),1))
            for e in ([1] if 1 in possible else possible):
                M[i].append((j,e));M[j].append((i,e))
        aux={}
        def reply(d,r):
            if (d,r) not in aux:
                y=aux[d,r]=var(); opts=[]
                for u,x in V[d].items():
                    e=1 if r==u else E[r][u]
                    if e==-1:continue
                    if e==1:opts.append(x)
                    else:
                        b=var();add([-b,e]);add([-b,x]);opts.append(b)
                add([-y]+opts)
            return aux[d,r]
        while monotonic()<end:
            S.conf_budget(16000)
            ans=S.solve_limited()
            if ans is False:return "unsat",stat
            if ans is None:return "cap",stat
            model={i for i in S.get_model() if i>0}
            A=[sum(1<<j for j,z in enumerate(row) if z in model) for row in E]
            h=[z|1<<i for i,z in enumerate(A)]
            nc=0
            for P in paths(A):
                add([-E[u][v] if j==i+1 else E[u][v]
                     for i,u in enumerate(P) for j,v in enumerate(P) if j>i])
                nc+=1
                if nc==240:break
            W=[sum(1<<r for r,x in v.items() if x in model) for v in V]
            gc=0
            for c,w in enumerate(W):
                for r in bits(w):
                    for d,e in M[c]:
                        if e in model and not W[d]&h[r]:
                            add([-V[c][r],-e,reply(d,r)]);gc+=1
                            if gc==450:break
                    if gc==450:break
                if gc==450:break
            stat["models"]+=1;stat["P6 cuts"]+=nc;stat["game cuts"]+=gc
            if not nc and not gc:
                return "relaxation-feasible",stat
        return "cap",stat

# Work first with a single bounded residual or with two bounded residuals.
# Then bound all singletons/pairs but leave selected cells unlimited.
# If a box is UNSAT, all coordinatewise smaller boxes are excluded.
def candidates(d):
    aut=[p for p in permutations(range(4)) if all(edge(d,i,j)==edge(d,p[i],p[j]) for i,j in pairs)]
    trans=[[masks.index(sum(1<<p[i] for i in bits(m))) for m in masks] for p in aut]
    def canonical(b):
        return min(tuple(b[t] for t in perm) for perm in trans)
    small=set()
    for i,j in pairs:
        k=4+pairs.index((i,j))
        for a,b,c in [(1,1,2),(1,2,1),(2,1,1)]:
            v=[0]*10;v[i],v[j],v[k]=a,b,c;small.add(canonical(v))
    double=set()
    for (i,j),(k,l) in combinations(pairs,2):
        for x in product((1,2),repeat=len({i,j,k,l})):
            v=[0]*10
            for u,a in zip(sorted({i,j,k,l}),x):v[u]=a
            p,q=4-v[i]-v[j],4-v[k]-v[l]
            if p<=0 or q<=0:continue
            v[4+pairs.index((i,j))]=p;v[4+pairs.index((k,l))]=q
            double.add(canonical(v))
    uniform=set()
    for a,b in [(1,2),(2,1),(2,2),(2,3),(3,2),(3,3),(4,2)]:
        v=[a]*4+[b]*6;uniform.add(canonical(v))
        if a<=3 and b<=2:
            for i in range(10):
                w=v.copy();w[i]=0;uniform.add(canonical(w))
            for i,j in combinations(range(10),2):
                w=v.copy();w[i]=w[j]=0;uniform.add(canonical(w))
    # Favor boxes involving all six pairs and the most permissive
    # coordinatewise variants before spending time on smaller boxes.
    return sorted(small),sorted(double),sorted(uniform,key=lambda b:(-b.count(0),-sum(b),b))

def subset(b,u):return all(y==0 or (0<x<=y) for x,y in zip(b,u))
end=monotonic()+240
plans={d:candidates(d) for d in (0,1,3)}
total=Counter(); work=Counter(); frontier={};basis={}
for case in cases:
    frontier[case]=[];basis[case]=[]
for phase in (0,1,2):
    pend={case:iter(plans[case[1]][phase]) for case in cases}
    counts=Counter()
    while pend and monotonic()<end:
        for case in list(pend):
            try:b=next(pend[case])
            except StopIteration:del pend[case];continue
            if any(subset(b,u) for u in basis[case]):
                counts[case,"covered"]+=1;continue
            s,st=solve(*case,b,min(end,monotonic()+(1.5 if phase<2 else 3.0)))
            counts[case,s]+=1;work.update(st)
            if s=="unsat":
                basis[case]=[u for u in basis[case] if not subset(u,b)]+[b]
            elif s=="relaxation-feasible":frontier[case].append(b)
            if monotonic()>=end:break
    print("phase",phase,"counts",sorted(counts.items()),flush=True)
    total.update(counts)
    if monotonic()>=end:break
for case in cases:
    print("case (rainbow,diagonals,full)",case,"maximal certified boxes",basis[case],
          "first feasible relaxation",frontier[case][:1],flush=True)
print("work",dict(work))
```
