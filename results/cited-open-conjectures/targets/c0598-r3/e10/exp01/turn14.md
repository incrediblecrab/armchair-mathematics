```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Generalize the clean-anchor square from (5,5) to every p>=4 with
# q=cap-3. In particular (4,4),(4,5),(4,6) were not covered at caps
# 7,8,9 respectively. A boundary vertex can be private to the UNIQUE
# nonneighbor when p=4; do not forbid that edge.
start=monotonic()
def bits(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t

def clean(p,q,diag,secs):
    n=24; cap=q+3; d=p+q
    A=range(p); B=range(p,d); O=range(d,n); X=range(2*d,n)
    Z=(d+1,d+2,2*d,2*d+1)
    E={ij:k+1 for k,ij in enumerate(combinations(range(n),2))}
    def e(i,j): return E[min(i,j),max(i,j)]
    fixed={}; C=[]; nv=len(E)
    def fix(i,j,b):
        v=e(i,j)
        assert v not in fixed or fixed[v]==bool(b)
        fixed[v]=bool(b)
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(ls):
        c=[]
        for z in ls:
            if abs(z) in fixed:
                if fixed[abs(z)]==(z>0): return
            else: c.append(z)
        C.append(c)
    for a,b in product(A,B): fix(a,b,1)
    for a,b in combinations(A,2):
        if a<3: fix(a,b,(a,b) in ((0,1),(0,2)))
    for a,r in product(range(d),range(d,2*d)): fix(a,r,r==d+a)
    for a,r in product(range(d),Z[2:]): fix(a,r,a==r-2*d+1)
    for a,r in product(range(3),range(2*d+2,n)): fix(a,r,0)
    for i,j in combinations(range(4),2): fix(Z[i],Z[j],(i,j) not in diag)
    # Under every t,b with t a same-shore nonneighbor, the only hard
    # component of O-N[t,b,x0] must be Z. x0's component in O-N[t,b]
    # is dominated by x0; hence Z cannot have an exit into N[x0] there.
    # A boundary y not in N[t,b] would then either enlarge Z or join it
    # to N[x0]. Both alternatives invalidate the hard component.
    for y in O:
        if y in Z: continue
        if any(fixed.get(e(y,t)) is False and fixed.get(e(y,b)) is False
               for t,b in product(range(3,p),B)):
            for z in Z: fix(y,z,0)
    C.extend([v if w else -v] for v,w in fixed.items())
    for y in O:
        if y not in Z:
            for t,b,z in product(range(3,p),B,Z):
                add([-e(y,z),e(t,y),e(b,y)])
    for y in X: add([e(y,a) for a in range(d)])
    for i in range(n):
        vs=[e(i,j) for j in range(n) if i!=j]
        free=[v for v in vs if v not in fixed]
        k=cap-sum(fixed.get(v,False) for v in vs)
        if k<0: return 'degree',0
        if k<len(free):
            c=CardEnc.atmost(free,k,top_id=nv,encoding=EncType.seqcounter)
            nv=c.nv; C.extend(c.clauses)
    # Component cover on the possible outside graph, forced threats only.
    G=[0]*n; P=[0]*n
    for (i,j),v in E.items():
        if fixed.get(v) is True: G[i]|=1<<j; G[j]|=1<<i
        if fixed.get(v) is not False: P[i]|=1<<j; P[j]|=1<<i
    outside=sum(1<<r for r in O); unseen=outside; viable=0
    while unseen:
        u=0; f=unseen&-unseen
        while f:
            u|=f
            f=sum((0,)) if not f else __import__('functools').reduce(int.__or__,(P[i] for i in bits(f)),0)&outside&~u
        unseen&=~u
        if not any(not(u&~(G[a]|G[b]|G[h]|(1<<h))) for a,b,h in product(A,B,range(n))):
            viable|=u
    if not viable: return 'forced cover',0
    R=list(bits(viable))
    # Symmetry: sort the B anchors jointly with their private witnesses.
    for b in range(p,d-1):
        pref=[]
        for v,w in ([(e(b,y),e(b+1,y)) for y in range(2*d+2,n)]+
                     [(e(b+d,y),e(b+1+d,y)) for y in range(d,d+p)]):
            add(pref+[-v,w]); z=new()
            add(pref+[v,w,z]); add(pref+[-v,-w,z]); pref=[-z]
    ij=list(combinations(range(6),2))
    def cut(path):
        return tuple(sorted((1 if j-i>1 else -1)*e(path[i],path[j])
               for i,j in ij if e(path[i],path[j]) not in fixed))
    cuts=set()
    def seed(path,can,cost,u):
        if len(path)==6:
            if path[0]<path[-1]: cuts.add(cut(path))
            return
        i=path[-1]
        for j in bits(can&(P[i] if cost<2 else G[i])):
            c=cost+int(not(G[i]>>j&1))
            v=u+int(not(G[i]>>j&1))+sum(e(k,j) not in fixed for k in path[:-1])
            if c==2 and v>5: continue
            seed(path+[j],can&~G[i]&~(1<<j),c,v)
    for i in range(n): seed([i],((1<<n)-1)^(1<<i),0,0)
    if () in cuts: return 'forced P6',0
    C.extend(cuts)
    K={(h,r):new() for h in range(n) for r in R}
    T={(h,r):new() for h in range(n) for r in R}
    for h in range(n):
        C.append([K[h,r] for r in R])
        for r in R:
            add([-K[h,r]]+([] if h==r else [-e(h,r)]))
            opts={ab:[] for ab in product(A,B)}
            for s in R:
                if s!=r and fixed.get(e(r,s)) is False: continue
                if s==r or fixed.get(e(r,s)) is True: w=K[h,s]
                else:
                    w=new(); add([-w,K[h,s]]); add([-w,e(r,s)])
                for ab in opts:
                    threats=[e(a,s) for a in ab]
                    if any(fixed.get(v) is True for v in threats): continue
                    free=[v for v in threats if v not in fixed]
                    if free:
                        t=new(); C.append([-t,w])
                        C.extend([[-t,-v] for v in free])
                    else: t=w
                    opts[ab].append(t)
            for ls in opts.values(): C.append([-T[h,r]]+ls)
            for g in range(n):
                add([-K[g,r],T[h,r]]+([] if g==h else [-e(g,h)]))
    visits=0
    with Solver(name='cadical195',bootstrap_with=C) as S:
        stop=min(start+257,monotonic()+secs)
        while monotonic()<stop:
            S.conf_budget(1000); ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits
            pos={v for v in S.get_model() if v>0}
            adj=[0]*n; visits+=1; batch=set()
            for (i,j),v in E.items():
                if v in pos: adj[i]|=1<<j; adj[j]|=1<<i
            def walk(path,can):
                if len(path)==6:
                    if path[0]<path[-1]: batch.add(cut(path))
                    return
                nbr=adj[path[-1]]
                for j in bits(can&nbr):
                    walk(path+[j],can&~nbr)
                    if len(batch)>=350: break
            for i in range(n):
                walk([i],((1<<n)-1)^(1<<i))
                if len(batch)>=350: break
            if not batch:
                print("P6-free restricted survivor ONLY",p,q,diag,adj,flush=True)
                return 'survivor',visits
            for cl in batch: S.add_clause(cl)
    return 'budget',visits

diags=[((0,2),(1,3)),((0,1),(2,3)),((0,3),(1,2))]
for q in (6,5,4):
    for diag in diags:
        print("clean",(4,q),"cap",q+3,"nonedges",diag,clean(4,q,diag,22),flush=True)

# Cap 9, (4,6), no clean anchor on the 4-side. Enumerate that side's
# entire marked structure up to permuting anchors/extras, including all
# legal internal edges. Six opposite private reps are zero A-masks.
# For each private x an escaping x-y-z must cover all A-nonneighbors.
# Additionally each opposite private x_b whose b misses y,z must touch
# {x,y,z}: otherwise x_b-b-a-x-y-z is an induced P6.
from functools import lru_cache
def matches(xs):
    if not xs: yield (); return
    i,*rest=xs
    yield from matches(rest)
    for j in rest:
        for m in matches([t for t in rest if t!=j]): yield ((i,j),)+m
def transf(row,perm):
    return tuple(sorted(sum(1<<perm[j] for j in bits(x)) for x in row))
perms=list(permutations(range(4)))
masks=[m for m in range(1,16) if m.bit_count()<=2]
C=Counter(); dist=Counter()
for row in combinations_with_replacement(masks,4):
    if row!=min(transf(row,p) for p in perms): continue
    C['incidence orbits']+=1
    cols=[sum(1<<i for i in range(4) if row[i]>>j&1) for j in range(4)]
    M=[1<<i for i in range(4)]+cols+[0]*6
    L=[]
    for mat in matches([i for i,v in enumerate(row) if v.bit_count()==1]):
        ns=[0]*4
        for a,b in mat: ns[a]|=1<<b; ns[b]|=1<<a
        es=[]
        for a in range(4):
            es.append([(y,z) for y,z in combinations(range(14),2)
                       if not (M[y]|M[z])&(1<<a)
                       and not (15&~(1<<a)&~ns[a]&~(M[y]|M[z]))])
        if all(es): L.append((mat,es))
    if L: C['feasible incidence orbits']+=1
    C['feasible labeled matchings']+=len(L); dist[len(L)]+=1
print("no-clean four-shore relaxation",dict(C),"matching histogram",dict(sorted(dist.items())))
```
