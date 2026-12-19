```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def append(g,m):
    return tuple(a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g))+(m,)

def has6(g):
    def rec(v,S,k):
        t=g[v]&S
        if k==1:return bool(t)
        return any(rec(w,S&~g[v],k-1) for w in bits(t))
    return any(rec(v,((1<<len(g))-1)^(1<<v),5) for v in range(len(g)))

def paired(p,b):
    s=len(p)
    return (tuple(x|(1<<(s+i)) for i,x in enumerate(p))+
            tuple((x<<s)|(1<<i)|(1<<(2*s)) for i,x in enumerate(b))+
            ((((1<<s)-1)<<s),))

def component(g,S):
    f=c=S&-S
    while f:
        z=0
        for v in bits(f):z|=g[v]
        f=z&S&~c
        c|=f
    return c

@lru_cache(None)
def truth(n):
    F=(1<<(1<<n))-1
    return F,tuple(F//((1<<(1<<i))+1)<<(1<<i) for i in range(n))+(0,)

def extension_rows(g):
    # h is last and is missed. All other incidences are variables.
    valid,pos=truth(len(g)-1)
    for I in combinations(range(len(g)),5):
        S=sum(1<<v for v in I)
        deg=[(g[v]&S).bit_count() for v in I]
        if sum(deg) not in (6,8) or max(deg)>2:continue
        ends=[]
        while S:
            C=component(g,S)
            S^=C
            A=[v for v in bits(C) if (g[v]&C).bit_count()<=1]
            if len(A)!=(1 if C.bit_count()==1 else 2):break
            ends.append(A)
        else:
            if len(ends)==1:choices=((v,) for v in ends[0])
            elif len(ends)==2:choices=((u,v) for u in ends[0] for v in ends[1])
            else:continue
            for J in choices:
                t=valid
                for i in I:t &= pos[i] if i in J else ~pos[i]
                valid^=t
    return valid

# Close the last seven-leaf pattern of turn 12 without another timed SAT
# call. Use the supplied minimum-order no-fold requirement. With empty B
# and independent P, call z an escape column if it meets p_i but misses b_i.
# Each p_i requires one such column to prevent projecting p_i to b_i.
# Enumerate EVERY single-column possibility, not a sampled witness.
s=7
g=paired((0,)*7,(0,)*7)
E={v&127:v for v in bits(extension_rows(g))
   if v>>7 and v.bit_count()<=7 and (v&127)&~(v>>7)
   and ((v>>7).bit_count()>1 or not (v&127)&~(v>>7))}
assert all(v==(S|((127^S)<<7)) for S,v in E.items())
# Check saturation before using nonadjacency between distinct escapes.
assert all(v.bit_count()==7 for v in E.values())
compat={}
for S,v in E.items():
    a=append(g,v)
    compat[S]={T for T,w in E.items() if T!=S and not has6(append(a,w))}
assert all(max(S.bit_count(),T.bit_count())<=2 and (S^T).bit_count()<=2
           for S,ns in compat.items() for T in ns)
print("7/7/7 empty B: saturated escape masks by size",
      sorted(Counter(S.bit_count() for S in E).items()),
      "compatible distinct pairs",sum(map(len,compat.values()))//2,flush=True)

# Duplicates would fold to one another, since these vertices are saturated.
# Enumerate actual escape families, using the five remaining degree slots
# per b_i. The three extra vertices in a surviving family must still be
# covered; their available leaf neighbors are calculated, not guessed.
families=[]
def fam(A,cand,covered,loads):
    if covered==127:
        families.append((A,loads))
    for j,S in enumerate(cand):
        Z=tuple(loads[i]+(not (S>>i&1)) for i in range(7))
        if max(Z)<=5:
            fam(A+(S,),[T for T in cand[j+1:] if T in compat[S]],covered|S,Z)
fam((),sorted(E),0,(0,)*7)
proofs=Counter()
for A,loads in families:
    free=[i for i in range(7) if loads[i]<5]
    left=9-len(A)
    if not free and left:
        proofs["no leaf can cover remainder"]+=1
    elif len(free)==1 and left:
        # Every remaining vertex is private to i. Other private groups
        # miss it for EVERY transversal; all escape vertices are saturated.
        # Its open neighborhood is therefore contained in N[b_i].
        i=free[0]
        assert all(z.bit_count()==7 for z in (E[S] for S in A))
        proofs["remaining private vertex folds to its only leaf"]+=1
    else:
        print("UNFINISHED family",A,loads,left)
print("escape-family sizes",dict(Counter(map(lambda x:len(x[0]),families))),
      "completion exclusions",dict(proofs),"first family",families[:1],flush=True)
assert sum(proofs.values())==len(families)

# Next smaller cell (7,6,6): fix BOTH the six-leaf graph and the
# representative graph up to simultaneous relabeling. Choose the marked
# transversal with the MOST representative edges for this cover. This is
# a choice of marking, not a restriction on the underlying graph.
atlas=[a for a in nx.graph_atlas_g() if len(a)==6]
pair=list(combinations(range(6),2))
def mask(a):
    return sum(((a[i]>>j)&1)<<k for k,(i,j) in enumerate(pair))
def graph(m):
    a=[0]*6
    for k,(i,j) in enumerate(pair):
        if m>>k&1:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def perm(m,pi):
    return sum(((m>>k)&1)<<pair.index(tuple(sorted((pi[i],pi[j]))))
               for k,(i,j) in enumerate(pair))
perm6=list(permutations(range(6)))
cores=[]
for H in atlas:
    p=tuple(sum(1<<v for v in H[i]) for i in range(6))
    hist=Counter()
    for I in combinations(range(6),4):
        m=sum(1<<i for i in I)
        d=sorted((p[i]&m).bit_count() for i in I)
        if d in ([1,1,2,2],[1,1,1,1],[0,1,1,2]):break
    else:
        cores.append(p)
def leaf_patterns(p):
    required=0
    for k,(i,j) in enumerate(pair):
        if not (p[i]>>j&1) and p[i]!=p[j]:required|=1<<k
    aut=[pi for pi in perm6 if all(((p[i]>>j)^(p[pi[i]]>>pi[j]))&1==0 for i,j in pair)]
    seen=set()
    opt=32767^required
    z=opt
    while True:
        m=required|z
        if m not in seen and m.bit_count()<=9: # 30-2|E(B)| >= 11
            b=graph(m)
            if max(x.bit_count() for x in b)<=4:
                seen.update(perm(m,pi) for pi in aut)
                if not has6(paired(p,b)):yield b
        if not z:break
        z=(z-1)&opt

def necessary(p,b):
    g=paired(p,b);s=6;D=63
    valid=extension_rows(g)
    rows=[]
    for v in bits(valid):
        M=v>>s;P=v&D
        if not M or v.bit_count()>7:continue
        if M.bit_count()==1:
            i=(M&-M).bit_length()-1
            if (P&~M).bit_count()>p[i].bit_count():continue
        rows.append(v)
    # We only need a set of distinct extra-column types here: dropping
    # repeats relaxes both upper capacities and the number of outsiders.
    # Repeats are NOT forbidden in actual graphs.
    pool=IDPool()
    with Solver(name="g4") as sol:
        y=[pool.id() for v in rows]
        def bound(L,k):
            if k<0:sol.add_clause([]);return
            if k>=len(L):return
            if k==0:
                for u in L:sol.add_clause([-u])
            else:
                for c in CardEnc.atmost(L,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                    sol.add_clause(c)
        bound(y,11)
        for i in range(12):
            bound([u for u,v in zip(y,rows) if v>>i&1],7-g[i].bit_count())
        bound([u for u,v in zip(y,rows) for _ in range((v>>6).bit_count()-1)],
              sum(7-g[i].bit_count() for i in range(6,12))-11)
        for i in range(6,12):
            sol.add_clause([u for u,v in zip(y,rows) if v>>i&1])
        for i in range(13):
            for j in range(13):
                if i!=j and not g[i]&~(g[j]|1<<j):
                    sol.add_clause([u for u,v in zip(y,rows) if v>>i&1 and not v>>j&1])
        return sol.solve()

start=monotonic()
for p in sorted(cores,key=lambda p:-sum(x.bit_count() for x in p)):
    roots=list(leaf_patterns(p))
    if not roots:continue
    stats=Counter();live=[]
    for b in roots:
        if monotonic()-start>255:break
        ok=necessary(p,b)
        stats["incidence-open" if ok else "incidence-UNSAT"]+=1
        if ok:live.append(mask(b))
    print("(7,6,6) core",p,"paired leaf orbits",len(roots),"processed",dict(stats),
          "open leaf codes",live,flush=True)
    if sum(stats.values())!=len(roots):
        print("UNFINISHED at core",p,flush=True)
        break
```
