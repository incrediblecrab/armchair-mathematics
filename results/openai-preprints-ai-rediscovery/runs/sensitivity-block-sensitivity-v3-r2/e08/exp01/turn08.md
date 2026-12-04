```python
# r=2: two accepting immediate predecessors force acceptance (a rejecting
# input can have at most one accepting deletion). Consequently an accepting
# B spans an accepting face in all its good extension directions, by joining
# two smaller faces inductively.
#
# If ALL minimal pairs have no bad extension, they and all minimal triples
# are unconditional positive certificates. A maximal rejecting set misses
# at most three coordinates and hits all those certificates by its complement:
# total mass <=3+h<=6. Otherwise choose a pair B and a bad extension i.
# Let D be B's bad extension directions, |D|<=2. Maximize a rejecting X
# containing B+i while forbidding D\{i}. Then X-i accepts by the good-face
# property. At X at most ONE extension accepts, since its accepting deletion
# costs 2. Hence X misses at most (|D|-1)+1 <=2 coordinates. Its complement
# hits EVERY minimal triple, since those are unconditional certificates.
# Therefore W>9 requires h + fractional pair matching number >7.
#
# An optimal fractional graph matching consists of disjoint weight-one edges
# and vertex-disjoint odd cycles with weight 1/2 per edge. Including h
# singletons, write k for the matching contribution and o for the number
# of cycles. k<=6 by seven-pair obstruction. Convert cycles to matchings
# (lose 1/2 each) to retain exactly 7.5. Then (k,o)=(5,5) or (6,3).
# Enumerate ALL such templates, allowing unspecified pairs to accept.
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def templates():
    for k,o in [(5,5),(6,3)]:
        for cs in combinations_with_replacement(range(1, k-o+2),o):
            rem=k-sum(cs)
            for h in range(rem+1):
                yield h,rem-h,tuple(2*c+1 for c in cs)

def make(h,e,cycles,radius,solver):
    n=h+2*e+sum(cycles)
    V=IDPool()
    bits=[1<<i for i in range(n)]
    pos=bits[:h]
    off=h
    for _ in range(e):
        pos.append(bits[off]|bits[off+1])
        off+=2
    for c in cycles:
        for j in range(c):
            pos.append(bits[off+j]|bits[off+(j+1)%c])
        off+=c
    lab=lambda S:V.id(('vertex',S))
    add=solver.add_clause
    add([-lab(0)])
    for i,b in enumerate(bits):
        add([lab(b) if i<h else -lab(b)])
    for B in pos:
        add([lab(B)])
    def gated(lits,bound,guard):
        if len(lits)<=bound: return
        if comb(len(lits),bound+1)<=35:
            for t in combinations(lits,bound+1):
                add([guard]+[-x for x in t])
        else:
            cnf=CardEnc.atmost(lits,bound=bound,vpool=V,encoding=EncType.seqcounter)
            for cl in cnf.clauses:
                add([guard]+cl)
    for size in range(radius+1):
        for els in combinations(bits,size):
            S=sum(els)
            guard=lab(S)
            dn=[lab(S^b) for b in els]
            up=[lab(S|b) for b in bits if not S&b] if size<radius else []
            # Reject: up + 2 down <= 3. Accept: up + 2 down <= 6.
            if size==radius:
                gated(dn,1,guard)
                gated([-x for x in dn],3,-guard)
            else:
                gated(up+dn+dn,3,guard)
                gated([-x for x in up+dn+dn],6,-guard)
            # If no bad direction of a known B occurs in S, S must accept.
            for B in pos:
                if B&S!=B or size<B.bit_count()+2: continue
                add([guard]+[-lab(B|b) for b in els if not B&b])

def test(prof,r,budget):
    with Solver(name='glucose4') as g:
        make(*prof,r,g)
        g.conf_budget(budget)
        return g.solve_limited()

profiles=list(templates())
print("exact mass-7.5 profiles:",len(profiles),flush=True)
for prof in profiles:
    res=test(prof,3,1200)
    print(prof, {True:"SAT",False:"UNSAT",None:"budget"}[res],flush=True)
```
