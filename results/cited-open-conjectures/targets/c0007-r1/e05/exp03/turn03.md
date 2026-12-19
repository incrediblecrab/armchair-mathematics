```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Cadical195
from pysat.card import CardEnc, EncType

def base(n):
    E = {p:i for i,p in enumerate(C(range(n),2),1)}
    ap = [[E[a,e],E[b,e],E[b,d],E[c,d]] for a,b,c,d,e in C(range(n),5)]
    return E,ap

def forbid(E,q):
    return [-E[p] for p in C(sorted(q),2)]

def timed(s,secs):
    tm=Timer(secs,s.interrupt)
    tm.daemon=True
    tm.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        tm.cancel()
        tm.join()
        s.clear_interrupt()

# f has bit T set iff some private left red edge is entirely red to T.
# To obtain rigorous lower bounds on f for every actual left tile,
# enlarge each separator vertex's private blue neighbourhood separately.
# No assumption is made that the four enlargements are jointly realizable.
perms=list(permutations(range(4)))
@lru_cache(None)
def orbit(f):
    ans=set()
    for p in perms:
        g=0
        for t in range(16):
            if (f>>t)&1:
                z=sum(1<<p[i] for i in range(4) if t>>i&1)
                g |= 1<<z
        ans.add(g)
    return tuple(sorted(ans))

E9,ap9=base(9)
freq=Counter()
graphs=0
seen_private=Counter()
with Glucose4(bootstrap_with=ap9+[forbid(E9,q) for q in C(range(9),3)]) as s:
    while s.solve():
        M=set(s.get_model())
        ed=frozenset(p for p,v in E9.items() if v in M)
        s.add_clause([-v if v in M else v for v in E9.values()])
        graphs+=1
        starts={b for b,c,d in C(range(9),3) if (b,d) not in ed and (c,d) not in ed}
        ns=sum(1<<i for i in range(9) if i not in starts)
        opts={ns}|{(1<<b)|(ns & ~((1<<(b+1))-1)) for b in starts}
        opts=sorted(B for B in opts if not any(B!=D and B&D==B for D in opts))
        edge_masks=[(1<<a)|(1<<b) for a,b in ed]
        edge_in=[int(any(x&e==e for e in edge_masks)) for x in range(512)]
        # Work with private red neighbourhood masks, complements of opts.
        opts=[511^B for B in opts]
        local=set()
        for a,b,c,d in CR(opts,4):
            ab,ac,ad,bc,bd,cd=a&b,a&c,a&d,b&c,b&d,c&d
            assert ab&cd  # some private vertex is red to all four
            arr=(511,a,b,ab,c,ac,bc,ab&c,d,ad,bd,ab&d,cd,ac&d,bc&d,ab&cd)
            f=sum(edge_in[x]<<t for t,x in enumerate(arr))
            freq[f]+=1
            local.add(orbit(f)[0])
        seen_private.update(local)
F=sorted({g for f in freq for g in orbit(f)},key=int.bit_count)
minimal=[]
for f in F:
    if not any(x&f==x for x in minimal):
        minimal.append(f)
reps=sorted({orbit(f)[0] for f in minimal})
print("private graphs, unordered four-column choices, labelled lower-bound profiles, minimal labelled, minimal orbits:",
      graphs,sum(freq.values()),len(F),len(minimal),len(reps),flush=True)

def facets(f):
    return [t for t in range(16) if f>>t&1 and not any(
        f>>(t|1<<j)&1 for j in range(4) if not t>>j&1)]
for f in reps:
    print("orbit",hex(f),"maximal extendible separator sets (four-bit masks)",facets(f),
          "orbit size",len(orbit(f)),"private graphs realizing relaxed orbit",seen_private[f])
print(flush=True)

# For each facet X, R+X must be red-K4-free, even when X itself
# is not a red clique. Every right K5 is also forbidden, since a
# private left vertex is red to all four separator vertices.
# In a K4-free AP5-free domain the red degree is <=9, and every
# red edge has <=4 common red neighbours (those form a blue clique).
# For a pair of red neighbours we encode the latter only conditionally.
def instance(n,domains,global_k5):
    E,cnf=base(n)
    top=len(E)
    def edge(a,b):
        return E[min(a,b),max(a,b)]
    def atmost(lits,k,guard=None):
        nonlocal top
        if len(lits)<=k: return
        enc=CardEnc.atmost(lits,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=enc.nv
        cnf.extend(cl if guard is None else [-guard]+cl for cl in enc.clauses)
    qs=set()
    if global_k5:
        cnf.extend(forbid(E,q) for q in C(range(n),5))
    # Bound degree for every domain, and require the AP5 peeling bound
    # on the largest near-tight ones.
    DD=sorted({tuple(sorted(D)) for D in domains})
    for D in DD:
        qs.update(C(D,4))
        for a in D:
            atmost([edge(a,b) for b in D if b!=a],9)
        if len(D)>=15:
            nD=len(D)
            atmost([-E[p] for p in C(D,2)],3*nD-6)
            # If nD=15 then sum(9-d_red) <= 3. At most three
            # vertices can have d_red<=8; obtain degree-9 indicators.
            if nD==15:
                flags=[]
                for a in D:
                    top+=1
                    flag=top
                    flags.append(flag)
                    atmost([-edge(a,b) for b in D if a!=b],5,flag)
                atmost([-v for v in flags],3)
    cnf.extend(forbid(E,q) for q in sorted(qs))
    return E,cnf

# First check the 15-vertex obstruction; if established, every profile
# with a facet of size >=3 is excluded without solving a 16-vertex tile.
E15,cnf15=instance(15,[range(15)],False)
with Glucose4(bootstrap_with=cnf15) as s:
    test15=timed(s,28)
    print("K4/AP5 on 15 (False=UNSAT)",test15,"conflicts",s.accum_stats()['conflicts'],flush=True)
    if test15:
        M=set(s.get_model())
        print("15-red-mask",hex(sum(1<<(v-1) for v in E15.values() if v in M)),flush=True)

# Run the weakest necessary right-tile instances, retaining orientation.
deadline=monotonic()+145
counts=Counter()
for f in sorted(minimal,key=lambda x:(max(t.bit_count() for t in facets(x)),x)):
    sizes=[t.bit_count() for t in facets(f)]
    if max(sizes)==4 or (max(sizes)>=3 and test15 is False):
        counts["excluded by large facet"]+=1
        continue
    if monotonic()+1>=deadline:
        counts["not run"]+=1
        continue
    DD=[list(range(4,16))+[j for j in range(4) if t>>j&1] for t in facets(f)]
    E,clauses=instance(16,DD,True)
    with Glucose4(bootstrap_with=clauses) as s:
        ans=timed(s,min(9,deadline-monotonic()))
        counts[str(ans)]+=1
        print("right necessary",hex(f),facets(f),ans,s.accum_stats()['conflicts'],flush=True)
        if ans:
            M=set(s.get_model())
            print("right relaxed red mask",hex(sum(1<<(v-1) for v in E.values() if v in M)),flush=True)
print("right necessary summary",dict(counts))
```
