```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from pysat.solvers import Solver

# Hard seed Q=K6, P=K6, only q_i p_i between them. First test the class
# where the remaining vertices U form a clique, with arbitrary contacts.
# Allow arbitrary nonempty bags to replace individual P or U vertices,
# preserving complete or empty joins between bags. An outside cop in the
# robber's bag wins: stay while a Q cop moves to a common Q contact;
# every exit from the bag is already guarded by the outside cop.
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s ^= v
def bm(it): return sum(1<<i for i in it)
def add(g,m):
    return tuple(v|(((m>>i)&1)<<len(g)) for i,v in enumerate(g))+(m,)
def p6(g):
    full=(1<<len(g))-1
    def grow(p,av):
        if len(p)==6: return p
        u=p[-1]; rest=av&~(g[u]|1<<u)
        for v in bits(av&g[u]):
            h=grow(p+(v,),rest)
            if h: return h
    return next((h for u in range(len(g)) if (h:=grow((u,),full^(1<<u)))),None)

Q=range(6)
seed=tuple((63^(1<<i))|(1<<(6+i)) for i in Q)+tuple(
    ((63^(1<<i))<<6)|(1<<i) for i in Q)
pairs=list(combinations(Q,2))
triples=[bm(s) for s in combinations(Q,3)]
# If some u sees >=4 vertices of P, opening u plus two Q cops covering
# the missing indices wins. Thus all P-contact masks have size <=3.
# Delta joins indices cooccurring in any U vertex's P-contact mask.
# At (p_j,q_a,q_b), all surviving robbers are in U. For each u' seeing
# p_j, p_j->u' plus ANY two Q targets forces >=3 choices in
# S_P(r) \ S_P(u'). Thus S_P(r) is a triangle disjoint from N_Delta[j]
# whenever p_j sees any U vertex. This is necessary for EVERY opening.
hist=Counter(); residual=[]
for e in range(1<<15):
    nb=[1<<j for j in Q]
    for k,(i,j) in enumerate(pairs):
        if e>>k&1: nb[i]|=1<<j; nb[j]|=1<<i
    tri=[t for t in triples if all(nb[j]&t==t for j in bits(t))]
    opts=[[t for t in tri if not nb[j]&t] for j in Q]
    if any(nb[j]!=1<<j and not opts[j] for j in Q):
        hist["triangle obligation fails"]+=1
    elif not e:
        hist["no cooccurrence edge"]+=1
    else:
        residual.append((e,nb,opts))
        hist["covered by triangle obligations"]+=1
print("All 32768 labeled cooccurrence graphs:",dict(hist))
assert len(residual)==10
swaps=0
for e,nb,opts in residual:
    assert all(len(L)==1 and L[0]==63^nb[j] for j,L in enumerate(opts))
    assert all(nb[j].bit_count()==3 for j in Q)
    # Choose j, and any u' with exactly the forced opposite triple as its
    # P-contact set (one exists by the opening obligation). For ANY Q
    # contact a of u', open p_j,q_a,q_a. Every surviving robber r must
    # have that very same P-contact set. Swap to q_j,u',q_a. Its occupied
    # U bag or clique guards every U exit; u' sees every feasible P exit.
    for j in Q:
        t=opts[j][0]
        for a in Q:
            assert not (t&~t)
            # Check legal simultaneous moves explicitly on the labeled seed
            # plus representative u', for each possible selected contact a.
            h=add(seed,(t<<6)|(1<<a)); closed=[s|1<<k for k,s in enumerate(h)]
            assert all(closed[x]>>y&1 for x,y in zip((6+j,a,a),(j,12,a)))
            assert all(closed[12]>>(6+k)&1 for k in bits(t))
            swaps+=1
print("Residual graphs are exactly two disjoint triangles; verified labeled swaps",swaps)
print("Zero-edge case: any nonempty P-contact forces a triangle, impossible.",
      "If P is anticomplete to U and U nonempty, choose q_a seeing u':",
      "(p_a,q_a,q_a)->(q_a,u',q_a) leaves no exit. Empty U is immediate.")

# Independently test whether the two residual triple families and their
# 2-Q-avoidance obligations coexist with P6-exclusion. First require U
# to be a clique; then allow an arbitrary mutual link for each pair.
T=(7,56)
M=[q|(t<<6) for t in T for q in range(1,64)]
links={}; tally=Counter()
for i,m in enumerate(M):
    h=add(seed,m)
    for j in range(i):
        v=M[j]
        ok=tuple(link for link in (0,1) if p6(add(h,v|(link<<13))) is None)
        links[j,i]=ok
        tally[ok]+=1
print("P6-compatible pair link options for the 126 types:",dict(tally))
for clique in (True,False):
    with Solver(name="glucose4") as sat:
        for (i,j),ok in links.items():
            if not (1 in ok if clique else ok): sat.add_clause([-i-1,-j-1])
        for t in T:
            for a,b in pairs:
                sat.add_clause([j+1 for j,m in enumerate(M)
                                if m>>6==t and not m&((1<<a)|(1<<b))])
        sat.set_phases([-j-1 for j in range(len(M))])
        yes=sat.solve()
        selected=[M[i-1] for i in (sat.get_model() or []) if 1<=i<=len(M)]
        print("both opposite-triple families avoid every Q pair; U",
              "clique" if clique else "unconstrained","SAT" if yes else "UNSAT",
              "selected types" if yes else "",selected)
        if yes and clique:
            g=seed
            for m in selected: g=add(g,m|(((1<<len(g))-1)^4095))
            assert p6(g) is None
            print("actual P6-free representative order",len(g),
                  "edges",sum(s.bit_count() for s in g)//2)
```
