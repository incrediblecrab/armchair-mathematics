```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

start = monotonic()
N = 25
V = range(N)
E = list(combinations(V, 2))
T = list(combinations(V, 3))

# New global restriction: a full blue 7-clique is uniquely determined
# by its fourth vertex.  At outer peel round r remove the first active
# edge in each column (odd r), or last in each row (even r). The
# residual cannot contain the reflected/standard path of length 8-r:
# the first edge of such a path survived and has an extending edge.
# From a blue clique q1<...<q7, after one peel q2,...,q7 remain a
# clique; after two, q2,...,q6 remain, etc. At each step the extremal
# clique edge MUST be the deleted edge (otherwise extend through the
# clique). Thus the globally functional predecessor chain is
# q4 -> q5 -> q3 -> q6 -> q2 -> q7 -> q1 at rounds 6,5,4,3,2,1.
path = (0,7,1,6,2,5,3,4)
chain = (3,4,2,5,1,6,0)
def audit(red, n):
    blue = {(i,j) for i,j in combinations(range(n),2) if (i,j) not in red}
    active = set(blue)
    maps = []
    for r in range(1,7):
        f = {}
        for i,j in sorted(active):
            if r%2: f.setdefault(j,i)
            else: f[i] = j
        active -= {tuple(sorted((x,y))) for x,y in f.items()}
        maps.append(f)
    assert not active
    med = {}
    for q in combinations(range(n),7):
        if all(e in blue for e in combinations(q,2)):
            for step,(a,b) in enumerate(zip(chain,chain[1:])):
                assert maps[5-step][q[a]] == q[b]
            assert med.setdefault(q[3],q)==q
    return len(med)

# Positive controls with genuinely overlapping cliques, not just blocks.
# Every 7-subset in the control is tested, independently of its word.
controls = Counter()
for left in combinations(range(8),1):
    for right in combinations(sorted(set(range(8))-set(left)),1):
        a,b = sorted((left[0],right[0]))
        if (a,b) not in {tuple(sorted(e)) for e in zip(path,path[1:])}: continue
        controls[audit({(a,b)},8)] += 1
red21 = {(i,j) for i,j in combinations(range(21),2) if i//7 != j//7}
assert audit(red21,21)==3
print("functional-chain controls: number of cliques -> number of K8 controls",
      sorted(controls.items()),"21-vertex control 3",flush=True)

P = IDPool()
S = Solver(name="m22")
add = S.add_clause
R = [[0]*N for _ in V]
O = [[0]*N for _ in V]
D = {}
for i,j in E: R[i][j] = R[j][i] = P.id()

def AND(*xs):
    z=P.id()
    for x in xs: add([-z,x])
    add([z]+[-x for x in xs])
    return z
def OR(a,b):
    z=P.id()
    add([-a,z]); add([-b,z]); add([a,b,-z])
    return z
def tally(xs,k):
    old=[]
    for x in xs:
        new=[P.id() for _ in range(min(k,len(old)+1))]
        for j,z in enumerate(new):
            a=old[j:j+1]
            b=old[j-1:j] if j else []
            if a: add([-a[0],z])
            add([-x,z]+[-y for y in b])
            add([-z,x]+a)
            if b: add([-z]+a+b)
        old=new
    return old

for i,j in E:
    d=D[i,j]=P.id()
    O[i][j]=AND(R[i][j],d)
    O[j][i]=AND(R[i][j],-d)
for a,b,c in T:
    add([-R[a][b],-R[b][c],-D[a,c]])
    add([-R[a][b],-R[a][c],D[b,c]])
    add([-R[a][c],-R[b][c],D[a,b]])
for a,b,c,d in combinations(V,4):
    add([-R[a][b],-R[b][c],-R[c][d],-R[a][d]])

active={(i,j):-R[i][j] for i,j in E}
holes=[]
sel=[]
for r in range(1,7):
    nxt={}
    selected={}
    for f in V:
        seen=0
        line=([(i,f) for i in range(f)] if r%2 else
              [(f,j) for j in range(N-1,f,-1)])
        for e in line:
            if e not in active: continue
            x=active[e]
            selected[e]=AND(x,-seen) if seen else x
            if seen:
                if r==6: add([-x,-seen])
                else: nxt[e]=AND(x,seen)
                seen=OR(seen,x)
            else: seen=x
        if seen: holes.append(-seen)
    active=nxt
    sel.append(selected)
assert len(holes)==129
H=tally(holes,5)
add([-H[4]])

# For each possible median m, store one shared class, represented by
# its seven ordered positions. If nobody uses m it can remain inactive.
# Only allow position pairs that follow the actual, exact peel maps.
meds=list(range(3,22))
Q={}
used={}
for m in meds:
    on=used[m]=P.id()
    pos=[]
    for rank in range(7):
        if rank<3: allowed=range(rank,m-(2-rank))
        elif rank==3: allowed=(m,)
        else: allowed=range(m+rank-3,N-(6-rank))
        row={x:P.id() for x in allowed} if rank!=3 else {m:on}
        pos.append(row)
        add([-on]+list(row.values()))
        for lit in row.values(): add([-lit,on])
        for a,b in combinations(row.values(),2): add([-a,-b])
    for h in range(6):
        for i,x in pos[h].items():
            for j,y in pos[h+1].items():
                if i>=j: add([-x,-y])
    for t,(a,b) in enumerate(zip(chain,chain[1:])):
        layer=sel[5-t]
        for x,u in pos[a].items():
            for y,v in pos[b].items():
                e=tuple(sorted((x,y)))
                edge=layer.get(e)
                if (a-b)*(x-y)<=0 or not edge:
                    add([-u,-v])
                else:
                    add([-u,-v,edge])
                    add([-u,-edge,v])
    for x in V:
        lits=[row[x] for row in pos if x in row]
        if len(lits)==1: Q[m,x]=lits[0]
        else:
            q=Q[m,x]=P.id()
            add([-q]+lits)
            for y in lits: add([-y,q])
    for i,j in E: add([-Q[m,i],-Q[m,j],-R[i][j]])

defs=[[],[]]
sat=[]
selectors={m:[] for m in meds}
for v in V:
    fs=[]
    for h in (0,1):
        bits={x:O[v][x] if h==0 else O[x][v] for x in V if x!=v}
        count=tally(list(bits.values()),8)
        add([-count[7]])
        full=count[6]
        fs.append(full)
        defs[h].extend(-q for q in count[:7])
        options=[]
        for m in meds:
            if m==v: continue
            z=P.id()
            selectors[m].append(z)
            options.append(z)
            add([-z,full]); add([-z,used[m]])
            add([-z,bits[m]]); add([-z,-Q[m,v]])
            for x,b in bits.items():
                if x!=m:
                    add([-z,-b,Q[m,x]])
                    add([-z,b,-Q[m,x]])
        add([-full]+options)
    sat.append(AND(*fs))
for m in meds: add([-used[m]]+selectors[m])
for xs in defs:
    u=tally(xs,5)
    add([-u[4]])
    for i in range(1,5): add([-H[i-1],-u[4-i]])
add([-tally([-z for z in sat],9)[8]])

def cube(t):
    a,b,c=t
    return [sat[a],sat[b],sat[c],R[a][b],R[a][c],R[b][c]]
def gaps(t):
    a,b,c=t
    return b-a-1,c-b-1,24-c+a
# Only use analytic branch exclusions here: no dependency on a
# previous run's long bitmap. Retain the original physical ranks.
closed={t for t in T if sum(min(6,22-h) for h in gaps(t))<14}
zlist=[]
for t in T:
    c=cube(t)
    if t in closed: add([-x for x in c])
    else:
        z=P.id(); zlist.append(z)
        for x in c: add([-z,x])
add(zlist)

def cert(model):
    yes={x for x in model if x>0}
    r=[[q in yes for q in row] for row in R]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a]
           for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f]
               or r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    mask=sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])
    print("CANDIDATE lex-pair little-endian red mask",hex(mask),
          "MC4",rc,"/",comb(N,4),"standard AP8",bc,"/",comb(N,8),flush=True)
    assert rc==bc==0

found=False
empty=False
def solve(asm,budget):
    global found,empty
    S.conf_budget(budget)
    ans=S.solve_limited(assumptions=asm)
    if ans is False:
        co=S.get_core() or []
        add([-x for x in co])
        if not co: empty=True
    if ans is True:
        cert(S.get_model()); found=True
    return ans

# Separate the five exact edge levels. If h peel holes occur, there
# are 171+h red edges and only 8-2h vertex-degree deficits to spend.
# If p is the first blue predecessor of 25, all red neighbours of 25
# whose class containing 25 is full must also see p in that class.
levels=[]
for h in range(5):
    asm=([H[h-1]] if h else [])+[-H[h]]
    levels.append(asm)
cases=[]
numeric=Counter()
for h in range(5):
    for p in range(24):
        for before in (False,True):
            asm=levels[h]+[sel[0][p,24],D[p,24] if before else -D[p,24]]
            possible=any(p<=14-d and d+(14-d-p if before else p)<=8-2*h
                         for d in range(9-2*h))
            if not possible:
                add([-x for x in asm]); numeric[h]+=1
            else:
                cases.append((h,p,before,asm))
print("vars",P.top,"clauses",S.nof_clauses(),"numeric exclusions by h",dict(numeric),
      "surviving endpoint-level cases",len(cases),"setup",round(monotonic()-start,1),flush=True)

done=set()
for budget in (500,3000,16000,80000):
    for h,p,b,asm in reversed(cases):
        if monotonic()-start>157 or found or empty: break
        if (h,p,b) not in done and solve(asm,budget) is False: done.add((h,p,b))
    print("endpoint-level budget",budget,"UNSAT beyond numeric",
          sorted(Counter(h for h,p,b in done).items()),"remaining",len(cases)-len(done),
          "s",round(monotonic()-start,1),flush=True)
    if monotonic()-start>157 or found or empty or len(done)==len(cases): break
print("open endpoint cases (red edges, first blue predecessor 1-based, common side)",
      [(171+h,p+1,"before" if b else "after") for h,p,b,_ in cases if (h,p,b) not in done],
      flush=True)
if len(done)==len(cases): empty=True
order=sorted(T,key=lambda t:(-max(gaps(t)),t))
for budget in (220,1300,7000,35000):
    if found or empty: break
    for t in order:
        if monotonic()-start>261: break
        if t in closed: continue
        if solve(cube(t),budget) is False: closed.add(t)
        if found or empty: break
    print("triangle budget",budget,"excluded",len(closed),"unexcluded",2300-len(closed),
          "conflicts",S.accum_stats()["conflicts"],"s",round(monotonic()-start,1),flush=True)
    if monotonic()-start>261 or len(closed)==2300: break
print("global UNSAT",empty or len(closed)==2300,
      "lex-triple exclusion mask",hex(sum(1<<i for i,t in enumerate(T) if t in closed)))
S.delete()
```
