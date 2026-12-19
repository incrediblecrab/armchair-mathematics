```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195

start = monotonic()
V = tuple(range(21))
X, Y, Z = tuple(range(9)), tuple(range(9,18)), (18,19,20)
HR, HC = Y+Z, X+Z
pin = (15,2)
forced = {(b+i,b+(i+1)%9) for b in (0,9) for i in range(9)} | {pin}
E = [(u,v) for u in V for v in V if u != v and not (u in X and v in Y)
     and not any(b+5 <= u <= b+8 and b+1 <= v <= b+4 for b in (0,9))]
H = [(u,v) for u,v in E if u in HR and v in HC]
pool = IDPool()
new = pool.id
a = {e:new() for e in E}
cnf = [[a[e]] for e in forced]
def card(lits, k, equal=False):
    enc = CardEnc.equals if equal else CardEnc.atmost
    cnf.extend(enc(lits=list(lits),bound=k,vpool=pool).clauses)
for u in V:
    card([a[e] for e in E if e[0]==u], 3 if u in X else 4, True)
    card([a[e] for e in E if e[1]==u], 3 if u in Y else 4, True)

# Necessary strong-connectivity cuts on the two low shores. Enumerate only
# deletions that cover all compulsory external neighbors on the planted cycle.
for shore,rev in ((X,False),(Y,True)):
    for n in range(1,10):
        for tup in combinations(shore,n):
            U=set(tup)
            out = [(v if not rev else u,a[u,v]) for u,v in E
                   if (u in U and v not in U if not rev else v in U and u not in U)]
            compulsory = {v for v,l in out if any(l==a[e] for e in forced)}
            if len(compulsory)>=3: continue
            free=sorted({v for v,l in out}-compulsory)
            for more in combinations(free,min(2-len(compulsory),len(free))):
                S=compulsory|set(more)
                cnf.append([l for v,l in out if v not in S])

def mask(vs): return sum(1<<v for v in vs)
ALL=(1<<21)-1
deletions=[(t,ALL^mask(t)) for n in (0,1,2) for t in combinations(V,n)]
assert len(deletions)==232
def rows(chosen):
    g=[0]*21; gt=[0]*21
    for u,v in chosen: g[u]|=1<<v; gt[v]|=1<<u
    return g,gt
def reach(g,seed,allowed):
    seen=todo=seed
    while todo:
        b=todo&-todo
        add=g[b.bit_length()-1]&allowed&~seen
        todo=(todo^b)|add; seen|=add
    return seen
def failures(chosen):
    g,gt=rows(chosen)
    for S,K in deletions:
        b=K&-K
        for rev,graph in ((False,g),(True,gt)):
            side=reach(graph,b,K)
            if side!=K:
                L,R=(K^side,side) if rev else (side,K^side)
                yield S,L,R
def certificate(chosen):
    g,_=rows(chosen)
    result={}
    for u,v in sorted(chosen):
        g[u]^=1<<v
        for S,K in deletions:
            if u in S or v in S: continue
            L=reach(g,1<<u,K)
            if not (L>>v)&1:
                result[u,v]=(S,L)
                break
        g[u]^=1<<v
    return result
def chosen_by(s):
    true=set(s.get_model())
    return {e for e,l in a.items() if l in true}
def cut_clause(L,R):
    return [a[u,v] for u,v in E if (L>>u)&1 and (R>>v)&1]
def pin_case(i,j,t):
    L=set(range(i,9))|set(range(9+j,18))|set(Z[:t])
    R=set(V)-{0,9}-L
    return L,R,[-a[e] for e in E if e!=pin and e[0] in L and e[1] in R]

# Enumerate all 336 pinned cuts modulo permutations of the three hubs.
# Lazy clauses are globally valid, so reuse them across assumptions.
base=Cadical195(bootstrap_with=cnf)
survive=[]; hist=Counter(); baseline_best=(-1,None)
for i in range(3,10):
    for j in range(1,7):
        for t in range(4):
            L,R,ass=pin_case(i,j,t)
            while base.solve(assumptions=ass):
                chosen=chosen_by(base)
                bad=list(failures(chosen))
                if not bad:
                    survive.append((i,j,t))
                    cert=certificate(chosen)
                    score=len(set(H)&cert.keys())
                    hist[score]+=comb(3,t)
                    if score>baseline_best[0]:
                        baseline_best=(score,rows(chosen)[0])
                    if score==21:
                        assert len(chosen)==len(cert)==75
                        print("VERIFIED",rows(chosen)[0],"witnesses (arc:(S,Lmask))",cert,flush=True)
                        raise SystemExit
                    break
                for clause in {tuple(cut_clause(l,r)) for _,l,r in bad}:
                    base.add_clause(list(clause)); cnf.append(list(clause))
base.delete()
print("pinned cases supporting degrees and all 232 strong-connectivity tests:",
      len(survive),"of 168 hub-canonical;",sum(comb(3,t) for i,j,t in survive),"of 336 labelled",
      "\ncanonical survivors (first X suffix index,first Y suffix index,#left hubs):",survive,
      "\ncritical-heavy histogram for one strong model per surviving case, weighted by hub relabellings:",
      sorted(hist.items()),"\nbest baseline (#critical-heavy,outmasks):",baseline_best,flush=True)
if not survive: raise SystemExit

# Compress the joint SAT encoding to 24 possible witness slots. For a heavy
# witness (L,S,R), L cannot meet X while R meets Y: expansion on those two
# nonempty low sets in I+A would give |L|+|R| <= 12+12-3-3 = 18, not 19.
# Two L-without-X witnesses at the same tail have overlapping right sides
# (each contains >=7 X), forbidden by Lemma 2.1; dually for R-without-Y.
slots=[(0,u) for u in HR]+[(1,v) for v in HC]
active={s:new() for s in slots}
own={(d,e):new() for d in (0,1) for e in H}
left={}; right={}; sep={}
for e in H:
    p,q=own[0,e],own[1,e]
    cnf.extend([[-p,a[e]],[-q,a[e]],[-a[e],p,q],[-p,-q]])
card(active.values(),21,True)
for s in slots:
    d,k=s
    opts=[own[d,e] for e in H if e[d]==k]
    cnf.append([-active[s],*opts]); card(opts,1)
    for l in opts: cnf.append([-l,active[s]])
    for v in V:
        l,r,f=new(),new(),new()
        left[s,v],right[s,v],sep[s,v]=l,r,f
        cnf.extend([[l,r,f],[-l,-r],[-l,-f],[-r,-f],
                    [active[s],r if d==0 else l]])
        if d==0 and v in X: cnf.append([-l])
        if d==1 and v in Y: cnf.append([-r])
    card([sep[s,v] for v in V],2)
    for e in E:
        u,v=e
        cl=[-a[e],-left[s,u],-right[s,v]]
        if e in H and e[d]==k:
            o=own[d,e]
            cl.append(o)
            cnf.extend([[-o,left[s,u]],[-o,right[s,v]]])
        cnf.append(cl)
    # Both sides cannot be high-only: the other 20 heavy arcs would then
    # be covered by <=5 high copies, each of heavy degree <=3. The last
    # bound at a hub uses X->z and z->Y forced by deleting the other hubs.
    # Consequently the opposite low side is nonempty. Expansion on it
    # bounds the high neighbors of the all-high side, in I+A, by three.
    A,B=(HR,HC) if d==0 else (HC,HR)
    side=left if d==0 else right
    nb={v:new() for v in B}
    card(nb.values(),3)
    for v in Z: cnf.append([-side[s,v],nb[v]])
    for e in H:
        u,v=e if d==0 else e[::-1]
        cnf.append([-side[s,u],-a[e],nb[v]])
for e in H:
    u,v=e
    for w in HR:
        cnf.append([-own[0,e],-active[1,v],-left[(0,u),w],-left[(1,v),w]])
    for w in HC:
        cnf.append([-own[1,e],-active[0,u],-right[(1,v),w],-right[(0,u),w]])

solver=Cadical195(bootstrap_with=cnf)
cases=[]
for i,j,t in survive:
    L,R,ass=pin_case(i,j,t)
    assert (i==9) != (j==1), (i,j,t)
    d=0 if i==9 else 1
    s=d,pin[d]
    cases.append(((i,j,t),ass+[own[d,pin]]+[left[s,v] for v in L]+
                  [right[s,v] for v in R]+[sep[s,0],sep[s,9]]))
print("joint formula:",pool.top,"variables,",len(cnf),"clauses",flush=True)
excluded=[]; witnesses_seen=0; rounds=0
while cases and monotonic()-start<275:
    rounds+=1
    remaining=[]
    for idx,(key,ass) in enumerate(cases):
        if monotonic()-start>=275:
            remaining.extend(cases[idx:]); break
        solver.conf_budget(1800)
        res=solver.solve_limited(assumptions=ass)
        if res is False:
            excluded.append(key)
            continue
        remaining.append((key,ass))
        if res is None: continue
        chosen=chosen_by(solver)
        bad=list(failures(chosen)); cert=certificate(chosen)
        assert len(chosen)==75 and len(set(H)&chosen)==21 and chosen==cert.keys()
        witnesses_seen+=1
        if not bad:
            print("VERIFIED; labels X=0..8,Y=9..17,Z=18..20; outmasks",rows(chosen)[0],
                  "all 75 arc witnesses (arc:(deleted tuple,reachable mask))",cert,flush=True)
            raise SystemExit
        if witnesses_seen<=3:
            print("all-heavy witnessed, NOT strong:",key,rows(chosen)[0],
                  "first failing (S,Lmask,Rmask)",bad[0],flush=True)
        for cl in {tuple(cut_clause(l,r)) for _,l,r in bad}: solver.add_clause(list(cl))
    cases=remaining
    if rounds==1 or not cases:
        print("joint round",rounds,"UNSAT",len(excluded),"pending",len(cases),flush=True)
print("joint UNSAT cases:",excluded,"\nunresolved:",[k for k,_ in cases],
      "\nall-witness nonstrong models:",witnesses_seen,"rounds:",rounds,flush=True)
solver.delete()
```
