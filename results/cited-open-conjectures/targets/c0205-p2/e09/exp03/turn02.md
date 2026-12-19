```python
from itertools import product, combinations
from collections import Counter
from math import comb
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

V = tuple(range(21))
X, Y, Z = set(range(9)), set(range(9,18)), {18,19,20}
HR, HC = Y|Z, X|Z
pin = (15,2)
forced = {(b+i,b+(i+1)%9) for b in (0,9) for i in range(9)} | {pin}
E = [(u,v) for u in V for v in V if u!=v and not (u in X and v in Y)
     and not any(b+5<=u<=b+8 and b+1<=v<=b+4 for b in (0,9))]
def mask(s): return sum(1<<v for v in s)
def pin_cases():
    for i,j,t in product(range(3,10),range(1,7),range(4)):
        L=set(range(i,9))|set(range(9+j,18))|set(sorted(Z)[:t])
        R=set(V)-{0,9}-L
        yield (i,j,t), L,R

# In B=I+A every high copy has degree 5. A witness has size-sum 19
# and spends 17 missing incidences, disjoint at a common endpoint.
# Two isolated heavy copies would waste 32 of the available slack.
h=12*4-9*3
slack=24*(21-5)-h*(19-2)
print("heavy arcs / total spent / total capacity / slack / cost of two isolates:",
      h,h*17,24*16,slack,2*16,flush=True)
assert 2*16>slack

# If two high rows have identical neighborhoods, any common high column c
# gives an off-diagonal arc uc in at least one row. In its witness replace
# column c by the other identical row: a forbidden zero rectangle of
# size-sum 19 (the column side remains nonempty since c is high).
# Thus identical high rows would both be isolated heavy copies. Dually for
# columns. With no identical high rows, enumerate possible small all-high
# tail sides: the t-1 other rows each need 5 DIFFERENT entries in a
# common universe of size t+2 (the tight neighborhood minus the head).
def small_possible(t):
    return t+3>=5 and comb(t+2,5)>=t-1
print("all-high side size / possible without twins:",[(t,small_possible(t)) for t in range(1,9)])
assert all(not small_possible(t) for t in (1,2,3))

# Enumerate the count profiles of EVERY prospective heavy witness, not
# just the 336 pinned ones. On a nonempty low row subset expansion must
# give |subset|+3 neighbors, all high and outside the right side.
# Impose the dual bound on a nonempty low column subset as well.
def admissible(l,r):
    lx,ly,lz=l; rx,ry,rz=r
    if not (ly+lz and rx+rz): return False
    if lx and lx+3>12-rx-rz: return False
    if ry and ry+3>12-ly-lz: return False
    if lx==0 and not small_possible(sum(l)): return False
    if ry==0 and not small_possible(sum(r)): return False
    return True
def counts(S): return (len(S&X),len(S&Y),len(S&Z))
profiles=Counter()
labelled=Counter()
for sx,sy,sz in product(range(3),repeat=3):
    if sx+sy+sz!=2: continue
    rem=(9-sx,9-sy,3-sz)
    ds=comb(9,sx)*comb(9,sy)*comb(3,sz)
    for l in product(*(range(v+1) for v in rem)):
        r=tuple(v-w for v,w in zip(rem,l))
        if not admissible(l,r): continue
        q=l[0]+r[1]
        profiles[q]+=1
        labelled[q]+=ds*comb(rem[0],l[0])*comb(rem[1],l[1])*comb(rem[2],l[2])
print("surviving general cut profiles by low spend:",sorted(profiles.items()),
      "\nlabelled cut counts (not marked with an arc):",sorted(labelled.items()),flush=True)
pc=[(key,L,R) for key,L,R in pin_cases() if admissible(counts(L),counts(R))]
print("pinned cuts passing count profile filter:",len(pc),"canonical,",
      sum(comb(3,key[2]) for key,L,R in pc),"labelled",flush=True)

# The 12x12 high block contains the 21 heavy arcs AND the 3 hub diagonals.
# Each other cell can be spent once at its row and once at its column.
high_capacity=2*(12*12-(h+3))
need_low=h*17-high_capacity
sums={0}
for _ in range(h): sums={a+b for a in sums for b in profiles}
print("high-only missing incidence capacity:",high_capacity,
      "necessary total low spend:",need_low,
      "attainable sums in independent 21-witness relaxation:",(min(sums),max(sums)),
      "number meeting necessary lower bound:",sum(q>=need_low for q in sums),flush=True)
assert max(sums)<need_low

# Direct arc SAT positive control: realize the planted bridge and the exact
# degrees, lazily separate ALL 232 deletion sets, then count exactly which
# heavy arcs of the resulting graph actually have a witness.
pool=IDPool()
a={e:pool.id() for e in E}
cnf=[[a[e]] for e in forced]
for u in V:
    for ls,k in (([v for (i,j),v in a.items() if i==u],3 if u in X else 4),
                 ([v for (i,j),v in a.items() if j==u],3 if u in Y else 4)):
        cnf.extend(CardEnc.equals(ls,k,vpool=pool).clauses)
ALL=(1<<21)-1
dels=[(s,ALL^mask(s)) for k in (0,1,2) for s in combinations(V,k)]
assert len(dels)==232
def reach(g,b,K):
    seen=todo=b
    while todo:
        t=todo&-todo
        add=g[t.bit_length()-1]&K&~seen
        todo=(todo^t)|add; seen|=add
    return seen
def test(g,gt):
    bad=set()
    for s,K in dels:
        for G,rev in ((g,False),(gt,True)):
            L=reach(G,K&-K,K)
            if L!=K: bad.add((K^L,L) if rev else (L,K^L))
    return bad
def trial():
    deadline=monotonic()+70
    with Minisat22(bootstrap_with=cnf) as sat:
        pending=list(pc)
        while pending and monotonic()<deadline:
            more=[]
            for key,PL,PR in pending:
                if monotonic()>=deadline: break
                ass=[-v for e,v in a.items() if e!=pin and e[0] in PL and e[1] in PR]
                sat.conf_budget(350)
                ok=sat.solve_limited(assumptions=ass)
                if ok is False: continue
                more.append((key,PL,PR))
                if ok is None: continue
                truth=set(sat.get_model())
                edges={e for e,v in a.items() if v in truth}
                g=[0]*21; gt=[0]*21
                for u,v in edges: g[u]|=1<<v; gt[v]|=1<<u
                bad=test(g,gt)
                if bad:
                    for L,R in bad:
                        sat.add_clause([v for (i,j),v in a.items() if L>>i&1 and R>>j&1])
                    continue
                heavy=sorted((u,v) for u,v in edges if u in HR and v in HC)
                witnesses={}
                for u,v in heavy:
                    g[u]^=1<<v
                    for s,K in dels:
                        if u in s or v in s: continue
                        L=reach(g,1<<u,K)
                        if not L>>v&1:
                            witnesses[u,v]=(s,L); break
                    g[u]^=1<<v
                assert len(edges)==75 and len(heavy)==21 and pin in witnesses
                print("strong pinned control (NOT a counterexample):",key,
                      "\noutmasks:",g,"\nstrong deletion sets:",len(dels),
                      "\ncritical heavy witnesses (deleted labels,reachable mask):",witnesses,
                      "\nnoncritical heavy arcs:",sorted(set(heavy)-witnesses.keys()),flush=True)
                return
            pending=more
    print("no positive control obtained within control budget",flush=True)
trial()
```
