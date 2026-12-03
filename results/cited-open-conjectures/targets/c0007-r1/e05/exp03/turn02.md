```python
from itertools import combinations as C
from collections import Counter
from time import monotonic
from threading import Timer
from pysat.solvers import Glucose4

def base(n):
    E = {p:i for i,p in enumerate(C(range(n),2),1)}
    ap = [[E[a,e], E[b,e], E[b,d], E[c,d]] for a,b,c,d,e in C(range(n),5)]
    return E,ap

def forbid(E,q):
    return [-E[p] for p in C(sorted(q),2)]

def timed(s,secs):
    timer = Timer(secs,s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def certify(left_edges,right_edges):
    G = set(left_edges) | {(a+9,b+9) for a,b in right_edges}
    G.update((a,b) for a in range(9) for b in range(13,25))
    N = range(25)
    k = sum(all(p in G for p in C(q,2)) for q in C(N,6))
    ap = sum(not any(p in G for p in ((a,e),(b,e),(b,d),(c,d)))
             for a,b,c,d,e in C(N,5))
    print("assembled lex/LSB red mask",hex(sum(1<<i for i,p in enumerate(C(N,2)) if p in G)))
    print("direct counts red K6 / 177100, blue AP5 / 53130:",k,ap,flush=True)
    assert (k,ap)==(0,0)

seed = 0xaf575f7bfbbf3abff9abfff73ff852ff56fe9bafa0
seed_edges = {p for i,p in enumerate(C(range(1,20),2)) if seed>>i&1}
u = (4,5,7,9,10,11,12,13,15,16,17,18,19)
left = {(a,b) for a,b in C(range(13),2) if (u[a],u[b]) in seed_edges}

# Every red T in the extracted separator extends by a private red edge.
S = range(9,13)
for t in range(5):
    for T in C(S,t):
        if all(p in left for p in C(T,2)):
            assert any(all(p in left for p in C((a,b)+T,2)) for a,b in C(range(9),2))

# Thus the exact fixed-profile SAT problem is no red K4 anywhere in
# the right tile, no blue AP5, and the six prescribed separator colours.
E,ap = base(16)
units = [[E[a,b] if (a+9,b+9) in left else -E[a,b]] for a,b in C(range(4),2)]
fixed = ap + [forbid(E,q) for q in C(range(16),4)] + units
with Glucose4(bootstrap_with=fixed) as s:
    ans = timed(s,30)
    print("fixed left / unrestricted fresh right: vars, clauses, SAT, conflicts",
          len(E),len(fixed),ans,s.accum_stats()['conflicts'],flush=True)
    if ans:
        model = set(s.get_model())
        certify(left,{p for p,v in E.items() if v in model})

# Independent counting obstruction to the fixed-profile instance.
# Three passes (column minimum, row maximum, column minimum) leave
# no blue edge: reversing them gives cd, bd, be, ae with a<b<c<d<e.
# In a triangle-free red graph each red neighbourhood is a blue clique.
ub = lambda n: 3*n-6
print("triangle-free on 10: red edges <=",10*4//2,
      "but AP5-free requires >=",45-ub(10))
print("K4-free on 16: red degrees <=9, hence blue edges >=",
      16*(15-9)//2,"but AP5-free requires <=",ub(16),flush=True)

# Test a necessary condition even for NON-seed left tiles: each single
# separator vertex extends by a private red pair, since 9+1=10.
# Therefore there is no right K4 using at most one separator vertex.
# Turning all separator edges red is WLOG for this relaxation only.
relaxed = ap + [forbid(E,q) for q in C(range(16),4) if q[1]>=4]
relaxed += [[E[p]] for p in C(range(4),2)]
with Glucose4(bootstrap_with=relaxed) as s:
    ans = timed(s,35)
    print("right relaxation: SAT, conflicts",ans,s.accum_stats()['conflicts'],flush=True)
    if ans:
        M=set(s.get_model())
        print("relaxed right lex/LSB red mask",hex(sum(1<<(v-1) for v in E.values() if v in M)))

# Enumerate possible nine-vertex private left graphs. For a new rightmost
# vertex, admissible blue neighbourhoods B are precisely those containing
# no pair a<b with b a start (bd,cd blue for some b<c<d in the nine).
# Ignoring interactions among separator vertices gives rigorous LOWER
# bounds on h_L(T) by taking unions of up to |T| such B's.
E9,ap9=base(9)
hist=Counter()
graphs=0
complete=False
end=monotonic()+120
with Glucose4(bootstrap_with=ap9+[forbid(E9,q) for q in C(range(9),3)]) as s:
    while monotonic()<end:
        ans=s.solve()
        if not ans:
            complete=True
            break
        model=set(s.get_model())
        M=sum(1<<(v-1) for v in E9.values() if v in model)
        ed=[p for p,v in E9.items() if v in model]
        blue=set(E9)-set(ed)
        starts={b for b,c,d in C(range(9),3) if (b,d) in blue and (c,d) in blue}
        ns=sum(1<<i for i in range(9) if i not in starts)
        opts={ns}|{(1<<b)|(ns & ~((1<<(b+1))-1)) for b in starts}
        edge_masks=[(1<<a)|(1<<b) for a,b in ed]
        def omega_after(B):
            if any(not B&e for e in edge_masks):
                return 2
            return int(B!=511)
        unions={0}
        profile=[omega_after(0)]
        for t in range(1,5):
            unions={x|b for x in unions for b in opts}
            profile.append(min(map(omega_after,unions)))
        hist[tuple(profile)]+=1
        graphs+=1
        s.add_clause([-v if M>>(v-1)&1 else v for v in E9.values()])
print("nine-vertex enumeration complete?",complete,"graphs",graphs)
print("histogram of order-independent lower bounds h_L for |T|=0,1,2,3,4:",sorted(hist.items()))
```
