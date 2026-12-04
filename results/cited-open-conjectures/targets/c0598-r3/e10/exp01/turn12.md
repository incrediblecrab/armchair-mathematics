```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# (5,5), cap 8. A clean anchor a has only its private x outside.
# Turn 5 requires >=2 same-shore neighbors supporting >=4 outsiders
# whose nonempty anchor masks lie entirely among these neighbors.
# The capacity is exactly two: call the neighbors c,t. Each has only
# ONE slot left after its cross edges, private rep, and edge to a.
# Thus the hard component is precisely the two private reps of c,t and
# two extra singleton reps, one each. It must induce a C4: otherwise
# it is cop-win while u,b stay fixed, for u a same-shore nonneighbor of a.
#
# For EVERY choice of u and b this same square must be isolated in
# (G-D)-N[u,b]. Indeed x is universal in its component there (t-b-a-x
# argument of Turn 5, with t=u), and the hard square misses B. Hence
# any outside boundary vertex sees both nonneighbors of a or all of B.
# In particular NO designated private representative can be a boundary.
# Test all completions, including arbitrary edges on the opposite shore.
start=monotonic()
n=24; A=range(5); B=range(5,10); O=range(10,24)
a,c,t,u,v=range(5)
Z=(11,12,20,21)
def bits(m):
    while m:
        z=m&-m; yield z.bit_length()-1; m-=z

def clean(diag,seconds):
    E={ij:k+1 for k,ij in enumerate(combinations(range(n),2))}
    def e(i,j): return E[min(i,j),max(i,j)]
    fixed={}; C=[]; nv=len(E)
    def fix(i,j,w):
        k=e(i,j)
        assert k not in fixed or fixed[k]==bool(w)
        fixed[k]=bool(w)
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(ls):
        z=[]
        for k in ls:
            if abs(k) in fixed:
                if fixed[abs(k)]==(k>0): return
            else: z.append(k)
        C.append(z)
    for i,j in product(A,B): fix(i,j,1)
    for i,j in combinations(A,2):
        if i<3: fix(i,j,(i,j) in ((a,c),(a,t)))
    for i,j in product(range(10),range(10,20)): fix(i,j,j==10+i)
    for i,j in product(range(10),(20,21)): fix(i,j,i==j-19)
    for i,j in product((a,c,t),(22,23)): fix(i,j,0)
    for i,j in combinations(range(4),2):
        fix(Z[i],Z[j],(i,j) not in diag)
    for i,j in product(Z,range(10,20)):
        if j not in Z: fix(i,j,0)
    C.extend([k if w else -k] for k,w in fixed.items())
    for y in (22,23):
        add([e(y,i) for i in range(10)])
        for z in Z:
            for i,b in product((u,v),B): add([-e(z,y),e(y,i),e(y,b)])
    for i in range(n):
        vs=[e(i,j) for j in range(n) if i!=j]
        room=8-sum(fixed.get(k,False) for k in vs)
        free=[k for k in vs if k not in fixed]
        if room<0: return 'degree',0,0
        if room<len(free):
            f=CardEnc.atmost(free,room,top_id=nv,encoding=EncType.seqcounter)
            nv=f.nv; C.extend(f.clauses)
    # A surviving component must involve Z: the clean-anchor strategy
    # already wins on all other components. Do not prescribe which other
    # vertices belong to it, and do not require kernel states on Z itself.
    K={(h,r):new() for h in range(n) for r in O}
    T={(h,r):new() for h in range(n) for r in O}
    for h in range(n):
        C.append([K[h,r] for r in O])
        for r in O:
            add([-K[h,r]]+([] if h==r else [-e(h,r)]))
            opts={ij:[] for ij in product(A,B)}
            for s in O:
                if s!=r and fixed.get(e(r,s)) is False: continue
                if s==r or fixed.get(e(r,s)) is True: w=K[h,s]
                else:
                    w=new(); add([-w,K[h,s]]); add([-w,e(r,s)])
                for i,b in product(A,B):
                    vs=(e(i,s),e(b,s))
                    if any(fixed.get(k) is True for k in vs): continue
                    free=[k for k in vs if k not in fixed]
                    if free:
                        z=new(); C.append([-z,w])
                        C.extend([[-z,-k] for k in free])
                    else: z=w
                    opts[i,b].append(z)
            for ls in opts.values(): C.append([-T[h,r]]+ls)
            for g in range(n): add([-K[g,r],T[h,r]]+([] if h==g else [-e(h,g)]))
    F=[0]*n; P=[0]*n
    for (i,j),k in E.items():
        if fixed.get(k) is True: F[i]|=1<<j; F[j]|=1<<i
        if fixed.get(k) is not False: P[i]|=1<<j; P[j]|=1<<i
    def clause(path):
        return tuple(sorted((1 if j-i>1 else -1)*e(path[i],path[j])
                     for i,j in combinations(range(6),2) if e(path[i],path[j]) not in fixed))
    cuts=set()
    def seed(path,can,cost):
        if len(path)==6:
            if path[0]<path[-1]: cuts.add(clause(path))
            return
        i=path[-1]
        for j in bits(can&(F[i] if cost else P[i])):
            seed(path+[j],can&~F[i]&~(1<<j),cost or not (F[i]>>j&1))
    for i in range(n): seed([i],((1<<n)-1)^(1<<i),False)
    C.extend(cuts)
    visits=0
    with Solver(name='cadical195',bootstrap_with=C) as S:
        stop=min(start+263,monotonic()+seconds)
        while monotonic()<stop:
            S.conf_budget(1800); ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits,len(cuts)
            pos={k for k in S.get_model() if k>0}; visits+=1
            g=[0]*n
            for (i,j),k in E.items():
                if k in pos: g[i]|=1<<j; g[j]|=1<<i
            batch=set()
            def walk(path,can):
                if len(path)==6:
                    if path[0]<path[-1]: batch.add(clause(path))
                    return
                nbr=g[path[-1]]
                for j in bits(can&nbr):
                    walk(path+[j],can&~nbr)
                    if len(batch)>=350: break
            for i in range(n):
                walk([i],((1<<n)-1)^(1<<i))
                if len(batch)>=350: break
            if not batch:
                print("restricted survivor only",g,flush=True)
                return 'survivor',visits,len(cuts)
            for cl in batch: S.add_clause(cl)
            cuts.update(batch)
    return 'budget',visits,len(cuts)

for matching in (((0,2),(1,3)),((0,1),(2,3)),((0,3),(1,2))):
    print("clean root, square nonedges",matching,clean(matching,28),flush=True)

# No-clean case: every anchor has one or two of the four extra vertices.
# An anchor with two extra incidences has no same-shore neighbors; one
# with one incidence has at most one. Hence no hard component can use
# two colors among same-shore neighbors. By Turn 7 EVERY private x must
# have an induced escape x-y-z, with y,z missing a and covering every
# same-shore nonneighbor of a. The degree-one internal edges form a matching.
# Census each one-shore attachment profile up to row and column permutations.
def matching_patterns(available):
    if not available:
        yield (); return
    i,*rest=available
    yield from matching_patterns(rest)
    for j in rest:
        for tail in matching_patterns([v for v in rest if v!=j]): yield ((i,j),)+tail
perms=list(permutations(range(4)))
cp=[[sum(1<<p[j] for j in bits(m)) for m in range(16)] for p in perms]
def transforms(row):
    return {tuple(sorted(cm[x] for x in row)) for cm in cp}
rows=[z for z in range(1,16) if z.bit_count()<=2]
passed={}; stats=Counter()
for row in combinations_with_replacement(rows,5):
    orb=transforms(row)
    if row!=min(orb): continue
    stats['orbits']+=1
    cols=[sum(1<<i for i in range(5) if row[i]>>j&1) for j in range(4)]
    marks=[1<<i for i in range(5)]+cols+[0]*5
    ok=[]
    for match in matching_patterns([i for i in range(5) if row[i].bit_count()==1]):
        near=[0]*5
        for i,j in match: near[i]|=1<<j; near[j]|=1<<i
        if all(any(not ((s|t)>>a&1) and not ((31^(1<<a))&~near[a]&~(s|t))
                   for s,t in combinations(marks,2)) for a in range(5)):
            ok.append(match)
    if ok:
        stats['possible orbits']+=1; stats['column-labeled possible']+=len(orb)
        passed[row]=ok
print("no-clean one-shore relaxation",dict(stats),
      "distribution by number of feasible labeled matchings",dict(Counter(map(len,passed.values()))),
      flush=True)
print("remaining one-shore representatives",list(passed)[:120],flush=True)
```
