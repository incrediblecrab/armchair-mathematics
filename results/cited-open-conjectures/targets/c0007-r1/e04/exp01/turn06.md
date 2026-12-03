```python
from itertools import combinations as C, chain
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# At p=18 and cut size 26, deleting the two degree-3 gates and taking
# their common red neighbourhood retains the two degree-4 gates, their
# two four-vertex prefix packets (start plus three singletons), and the
# unique double-hit vertex D. This ordered 11-vertex core has no red K3:
# a red triangle would complete a red K5 with the two deleted gates.
#
# Enumerate ALL interleavings of this core, not samples of abstract graphs.
# Name the earlier retained gate A and the later one B; no order reversal.
P = tuple(range(1,10))
V = tuple(range(1,12))
E = {ij:i for i,ij in enumerate(C(V,2),1)}
def edge(a,b):
    return E[min(a,b),max(a,b)]

base = [[-E[ij] for ij in C(X,2)] for X in C(V,3)]
base += [[E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]] for a,b,c,d,e,f in C(V,6)]

def check(F, proof):
    n = 0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in chain(proof,['0']):
            if line.startswith('d'):
                continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            c = row[:-1]
            assert not s.propagate(assumptions=[-x for x in c])[0]
            n += 1
            if not c:
                return n
            s.add_clause(c)
    raise AssertionError("no contradiction")

def formula(word):
    groups = {x:tuple(i for i,t in zip(P,word) if t==x) for x in 'AB'}
    d = word.index('D')+1
    F = base.copy()
    F.append([E[10,11]])
    for t,q,other in [('A',10,11),('B',11,10)]:
        G = groups[t]
        for a,b in C((*G,q),2):
            F.append([-E[a,b]])
        for a in G:
            F.append([E[a,other]])
        F.append([-E[d,q]])
        if G[0]>d:
            # D and the actual start G[0] both see q; the start has an
            # AP4 before p, so D cannot precede it.
            F.append([])
    ss={G[0] for G in groups.values()}
    F += [[E[a,e],E[b,e],E[b,c]] for a,b,c,e in C(P,4) if a not in ss]
    return F,groups,d

def counts(red, starts):
    r=lambda a,b: edge(a,b) in red
    return (sum(all(r(a,b) for a,b in C(T,2)) for T in C(V,3)),
            sum(not any(r(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in C(V,6)),
            sum(a not in starts and not (r(a,e) or r(b,e) or r(b,c))
                for a,b,c,e in C(P,4)))

tick=monotonic()
hist=Counter()
proofsteps=0
feasible={}
for A in C(range(9),4):
    for d in range(9):
        if d in A:
            continue
        word=''.join('D' if i==d else 'A' if i in A else 'B' for i in range(9))
        F,G,D=formula(word)
        key=(sum(x=='A' for x in word[:d]),sum(x=='B' for x in word[:d]))
        if [] in F:
            hist[key,'start order impossible']+=1
            continue
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            if s.solve():
                red={v for v in s.get_model() if v>0}
                assert counts(red,{G['A'][0],G['B'][0]})==(0,0,0)
                feasible[word]=sum(1<<(v-1) for v in red)
                hist[key,'SAT']+=1
            else:
                proofsteps+=check(F,s.get_proof())
                hist[key,'checked UNSAT']+=1
print("11-core order inventory (A before D, B before D):")
for key in sorted({k for k,status in hist}):
    print(key,{status:hist[key,status] for status in
          ('start order impossible','checked UNSAT','SAT') if hist[key,status]})
print("total",sum(hist.values()),"SAT",len(feasible),"checked RUP additions",
      proofsteps,"elapsed",round(monotonic()-tick,2),flush=True)
if feasible:
    word=next(iter(feasible))
    print("first projected SAT word",word,"11-vertex red mask",hex(feasible[word]),
          "red K3, blue AP6, nonstart AP4 =", (0,0,0))

# Count the surviving orders of the ENTIRE prefix at equality, without
# pretending that satisfying the 11-core suffices for a full colouring.
# Four labelled four-vertex packets are internally ordered; the other two
# packet labels C,E designate the two degree-3 gates. For each high-packet
# core, merge C and E into its nine-letter word. Distinct full words are
# counted exactly once. Also impose the actual four starts' first-blue
# coverage: no additional vertex before the earliest start is possible.
from math import comb
shuffles=comb(17,4)*comb(13,4)
all_words=630*shuffles
surviving=len(feasible)*shuffles
print("fixed Q and fixed high pair: full prefix order words",all_words,
      "surviving the necessary core test",surviving,"eliminated",all_words-surviving)
if not feasible:
    print("Cut=26 excluded for all 35 Q placements and all 6 high pairs.")
else:
    # What blue edges does D necessarily use inside the two triples?
    # Classify all 64 choices exactly by incremental SAT on each surviving
    # order. For an UNSAT cell, only count a certified exclusion after a
    # fresh run with its assumptions as units and independent RUP checking.
    # This can identify order-independent forbidden incidence types.
    from time import monotonic as now
    freq=Counter()
    witness={}
    unfinished=0
    for mask in range(64):
        found=False
        for word in feasible:
            if now()-tick>250:
                unfinished+=1
                break
            F,G,d=formula(word)
            triples=G['A'][1:]+G['B'][1:]
            units=[[(-1 if mask>>i&1 else 1)*edge(d,b)] for i,b in enumerate(triples)]
            F+=units
            with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
                if s.solve():
                    red={v for v in s.get_model() if v>0}
                    assert counts(red,{G['A'][0],G['B'][0]})==(0,0,0)
                    witness[mask]=word
                    found=True
                    break
                proofsteps+=check(F,s.get_proof())
        else:
            freq['excluded']+=1
        if found:
            freq['possible']+=1
        if unfinished:
            break
    excluded=[i for i in range(mask+1-int(bool(unfinished))) if i not in witness]
    print("D-to-triples incidence types (bit=blue, A triple then B triple,",
          "each in increasing order):",dict(freq),"unchecked",64-sum(freq.values()),
          "checked excluded masks",excluded,"possible masks",sorted(witness),
          "cumulative RUP additions",proofsteps,flush=True)
```
