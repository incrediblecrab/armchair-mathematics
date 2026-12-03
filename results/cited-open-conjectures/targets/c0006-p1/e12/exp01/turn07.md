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
E = list(combinations(V,2))
T = list(combinations(V,3))
P = IDPool()
S = Solver(name="m22")
add = S.add_clause

# New cut: every full incoming/outgoing class is a blue 7-clique.
# For q1<...<q7 in ANY blue 7-clique:
#   first blue predecessor of q7 = q1   (extend a reflected AP7);
#   first blue successor of q4 = q5     (extend a standard AP7).
# These are GLOBAL functions, shared by all 50 classes. In particular
# p = first blue predecessor of 25 must be in every full class
# containing 25. Common red neighbours of p,25 all lie on one arc.
R=[[0]*N for _ in V]
O=[[0]*N for _ in V]
D={}
for i,j in E:
    R[i][j]=R[j][i]=P.id()
for i,j in E:
    d=D[i,j]=P.id()
    for a,b,t in ((i,j,d),(j,i,-d)):
        o=O[a][b]=P.id()
        add([-o,t]); add([-o,R[i][j]]); add([o,-t,-R[i][j]])
for a,b,c in T:
    add([-R[a][b],-R[b][c],-D[a,c]])
    add([-R[a][b],-R[a][c],D[b,c]])
    add([-R[a][c],-R[b][c],D[a,b]])
for a,b,c,d in combinations(V,4):
    add([-R[a][b],-R[b][c],-R[c][d],-R[d][a]])

def OR(x,y):
    z=P.id()
    add([-x,z]);add([-y,z]);add([-z,x,y])
    return z

def AND(*xs):
    z=P.id()
    for x in xs: add([-z,x])
    add([z]+[-x for x in xs])
    return z

F=[{} for v in V]
G=[{} for v in V]
for v in V:
    for dest,ran in ((F[v],range(v)),(G[v],range(v+1,N))):
        seen=0
        for x in ran:
            blue=-R[v][x]
            dest[x]=AND(-seen,blue) if seen else blue
            seen=OR(seen,blue) if seen else blue
        if v==24 and dest is F[v]:
            add(list(dest.values()))

# Forward totalizer. Outputs only used to bound excess above.
def total(xs,lim):
    if len(xs)==1: return list(xs)
    k=len(xs)//2
    a,b=total(xs[:k],lim),total(xs[k:],lim)
    c=[P.id() for _ in range(min(lim,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            if 0<i+j<=len(c):
                add(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[c[i+j-1]])
    return c

# Exact outer peel: if an edge survives six alternating extremal
# deletions, it is the seventh edge of a standard blue AP8.
active={(i,j):-R[i][j] for i,j in E}
holes=[]
for t in range(1,7):
    nxt={}
    for f in V:
        line=([(i,f) for i in range(f)] if t%2 else
              [(f,j) for j in range(N-1,f,-1)])
        seen=0
        for e in line:
            if e not in active: continue
            x=active[e]
            if seen:
                if t==6: add([-seen,-x])
                else: nxt[e]=AND(seen,x)
                seen=OR(seen,x)
            else: seen=x
        if seen: holes.append(-seen)
    active=nxt
assert len(holes)==129
H=total(holes,5)
add([-H[4]])

sat=[]
defs=[[],[]]
full={}
for v in V:
    seq=[x for x in V if x!=v]
    fs=[]
    for typ in (0,1):
        bits={x:(O[v][x] if typ==0 else O[x][v]) for x in seq}
        pref=[[]]
        for x in seq:
            bit=bits[x]
            old=pref[-1]
            new=[P.id() for _ in range(min(7,len(old)+1))]
            if len(old)==7: add([-old[6],-bit])
            for h,z in enumerate(new):
                a=old[h] if h<len(old) else 0
                b=old[h-1] if h else 0
                if a: add([-a,z])
                add(([-b] if b else [])+[-bit,z])
                add([-z]+([a] if a else [])+[bit])
                if b: add([-z]+([a] if a else [])+[b])
            pref.append(new)
        f=full[v,typ]=pref[-1][6]
        fs.append(f)
        defs[typ].extend(-z for z in pref[-1])
        for h,x in enumerate(seq):
            if h>=6:
                # The seventh element of the class is x.
                seventh=AND(bits[x],pref[h][5])
                for y,first in F[x].items():
                    add([-seventh,-first]+([bits[y]] if y!=v else []))
            if 3<=h<=len(seq)-4:
                fourth=AND(f,bits[x],pref[h][2],
                           *([-pref[h][3]] if h>=4 else []))
                for y,first in G[x].items():
                    add([-fourth,-first]+([bits[y]] if y!=v else []))
    sat.append(AND(*fs))

for xs in defs:
    u=total(xs,5)
    add([-u[4]])
    for i in range(1,5): add([-H[i-1],-u[4-i]])
add([-total([-z for z in sat],9)[8]])

prior=int("fffffffffffffff2229e7d2210c387e9000210303e0000008181c0f0000000000080601c00000000000008030070000000000000000400c00e0000000000000000000800c007000000000000000000000020018007000000000000000000000020008003000700000000000000000000000000000100072003cc000000000000000000000000000000018000cc02fffd804000000000000000000000000100018019800ff807fffe004010000000000000000020004401860196087f9277ff2ffff7f800d000800000000000000000200038801da12fd004ff89bff85bfffda0007c280a80000000000000600071006fe01fff0dfffcfbfff7dfffffffe93ffe0b00000200100040001003c003f803ff00fffc1fffe37ff51bffef4ff",16)
assert prior.bit_count()==576 and prior.bit_length()<=2300
def cube(tr):
    a,b,c=tr
    return [sat[a],sat[b],sat[c],R[a][b],R[a][c],R[b][c]]
closed={tr for j,tr in enumerate(T) if prior>>j&1}
for tr in closed: add([-x for x in cube(tr)])

# A triangle on three saturated vertices must exist. Encode that
# disjunction as well as running ordered-rank branches, so deductions
# in endpoint-only cubes can exploit all the closed triangle branches.
surv=[]
for tr in T:
    if tr not in closed:
        z=P.id()
        for x in cube(tr): add([-z,x])
        surv.append(z)
add(surv)

def cert(model):
    pos={x for x in model if x>0}
    r=[[q in pos for q in row] for row in R]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[a][d]
           for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f] or
               r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    mask=sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])
    print("CANDIDATE lex pairs bit 0 first",hex(mask),"MC4",rc,"/",comb(N,4),
          "standard AP8",bc,"/",comb(N,8),flush=True)
    assert rc==bc==0

found=False
global_unsat=False
stats=Counter()
def attempt(asm,budget):
    global found,global_unsat
    S.conf_budget(budget)
    ans=S.solve_limited(assumptions=asm)
    stats[str(ans)]+=1
    if ans is False:
        core=S.get_core() or []
        add([-x for x in core])
        if not core: global_unsat=True
    if ans is True:
        cert(S.get_model())
        found=True
    return ans

# In the disallowed arc each red neighbour of 25 has to spend
# a deficit in the class containing 25. The vertex's red degree
# deficit itself also counts, independently of these neighbours.
endcases=[]
numeric=[]
for p in range(24):
    for outside in (False,True):
        # D positive means (p,24) cannot contain a common neighbour;
        # i.e., all common neighbours must be earlier than p.
        asm=[F[24][p],D[p,24] if outside else -D[p,24]]
        impossible=True
        for dv in range(9):
            red=14-dv
            if red<p or red-p>23-p: continue
            lost=red-p if outside else p
            if dv+lost<=8:
                impossible=False
                break
        if impossible:
            add([-x for x in asm]); numeric.append((p+1,outside))
        else:
            endcases.append((p,outside,asm))
print("numeric endpoint exclusions",len(numeric),"remaining",len(endcases),
      "vars",P.top,"clauses",S.nof_clauses(),"setup s",round(monotonic()-start,1),flush=True)
exend=set()
for budget in (1000,6000,30000,150000):
    for p,o,asm in endcases:
        if found or global_unsat or monotonic()-start>67: break
        if (p,o) in exend: continue
        if attempt(asm,budget) is False: exend.add((p,o))
    print("endpoint budget",budget,"UNSAT beyond numeric",
          sorted((p+1,"before" if o else "after") for p,o in exend),
          "s",round(monotonic()-start,1),flush=True)
    if found or global_unsat or len(exend)==len(endcases) or monotonic()-start>67: break
if len(exend)==len(endcases): global_unsat=True

# Branch the original triangle hypothesis, grouped by the maximum
# rank. Start at the far end because its two full-class projections
# now communicate through the globally fixed first predecessor.
def key(tr):
    a,b,c=tr
    return (-c,-a,-b)
order=sorted(T,key=key)
for budget in (500,2400,12000,60000):
    if found or global_unsat: break
    for tr in order:
        if tr in closed: continue
        if monotonic()-start>266: break
        if attempt(cube(tr),budget) is False: closed.add(tr)
        if found or global_unsat: break
    print("triangle budget",budget,"closed",len(closed),"open",2300-len(closed),
          "calls",dict(stats),"conflicts",S.accum_stats()["conflicts"],
          "s",round(monotonic()-start,1),flush=True)
    if len(closed)==2300 or monotonic()-start>266: break
print("global UNSAT",global_unsat or len(closed)==2300,
      "new exclusions by triangle maximum",
      sorted(Counter(tr[2]+1 for j,tr in enumerate(T) if tr in closed and not(prior>>j&1)).items()))
print("cumulative lex-triple exclusion mask",hex(sum(1<<j for j,tr in enumerate(T) if tr in closed)))
S.delete()
```
