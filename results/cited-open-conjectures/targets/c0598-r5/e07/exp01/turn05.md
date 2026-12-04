```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver

rows = [
 (394254,296973,4395,91127,7720,441436,81064,177480,474764,177432,113649,210290,520180,172008,4104,79522,171336,80801,4387),
 (526350,561165,336891,182231,867884,535636,866476,539980,802444,533788,15288,894449,9682,1040372,532488,534538,10324,532488,10580,191475),
 (1839118,1056781,673787,364519,1996324,1840220,1713324,1865036,1847948,1316124,1932028,29704,1044401,2088402,2079892,28680,29704,1863764,161721,1209845,681971),
 (1581070,2506765,298875,597991,17956,4088924,4089004,1582408,3565196,4089116,4123644,4125708,59400,122849,1916786,4144132,57352,36706,53094,52969,53217,36706),
 (7356430,294925,729083,277511,280100,279636,279716,279876,280196,279828,8309756,8311820,8382476,118792,114673,97282,8318980,72708,73722,72708,72705,72705,72705)
]

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

pats={k:defaultdict(set) for k in (4,5)}
edges={k:list(combinations(range(k),2)) for k in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    for k in (4,5):
        if k==4 and (4,5) not in E: continue
        key=sum((e in E)<<j for j,e in enumerate(edges[k]))
        pats[k][key].add(tuple(sum(((i,j) in E)<<i for i in range(k))
                               for j in range(k,6)))

def run(d,closed,deadline):
    G=rows[d]
    n=len(G)
    assert all(G[i]>>i&1==0 and all(G[j]>>i&1 for j in bits(G[i])) for i in range(n))
    full=(1<<n)-1
    N=[m|1<<i for i,m in enumerate(G)]
    one=[[1,2,3,4]] if closed else []
    both=[]
    # x and y are adjacent representatives of successive robber replies.
    # Named replies and passes can also be represented by true twins.
    for k in (5,4):
        for s in combinations(range(n),k):
            key=sum(((G[s[i]]>>s[j])&1)<<l for l,(i,j) in enumerate(edges[k]))
            for ms in pats[k].get(key,()):
                c=[(-1 if m>>j&1 else 1)*(1+i+t*n)
                   for t,m in enumerate(ms) for j,i in enumerate(s)]
                if k==4: both.append(c)
                else: one.append(c)
    both+=one+[[v+n if v>0 else v-n for v in c] for c in one]
    # With open Q, dropping the Q-touch clause is sound. For these local
    # obligations a new universal Q-contact can dominate all missing types;
    # cops are NOT required to exploit it, so survival is inconclusive.
    def moves(C):
        return {tuple(sorted(v)) for v in product(*(bits(N[i]) for i in C))}
    def cmask(D):
        return sum(1<<j for j in set(D))
    def dominated(D):
        return N[D[0]]|N[D[1]]|N[D[2]]
    root=9+d if d else 4
    priv=[10+d,11+d,12+d,root]
    states=[((0,0,1),root)]+[(tuple(j for j in range(4) if j!=i),r)
                               for i,r in enumerate(priv)]
    # Interleave the five required states; a single eliminated state suffices.
    tests=[]
    for C,r in states:
        Ds=sorted(moves(C),key=lambda D:(
            (N[r]&~dominated(D)).bit_count(),-dominated(D).bit_count(),D))
        tests.append((C,r,Ds))
    first_known=[(2,(3,7,10)),(2,(0,1,11)),(0,(1,3,19)),None,None][d]
    order=[]
    if first_known:
        i,D=first_known
        assert D in tests[i][2]
        order.append((i,D))
    for j in range(max(len(x[2]) for x in tests)):
        for i,(_,_,Ds) in enumerate(tests):
            if j<len(Ds) and (i,Ds[j])!=first_known: order.append((i,Ds[j]))
    stats=Counter()
    next_moves={}
    with Solver(name='g4',bootstrap_with=both) as P:
        for i,D in order:
            if monotonic()>deadline: break
            C,r,_=tests[i]
            forced=[r+1]+[-(j+1) for j in set(D)]
            if D not in next_moves:
                es=sorted(moves(D),key=lambda E:-dominated(E).bit_count())
                next_moves[D]=[(cmask(E),full^dominated(E),[-n-j-1 for j in set(E)],E)
                               for E in es]
            es=next_moves[D]
            cuts=Counter()
            with Solver(name='g4',bootstrap_with=one) as S:
                while monotonic()<deadline:
                    if not S.solve(assumptions=forced):
                        print("d",d,"Q",("fixed" if closed else "extendible"),
                              "ELIMINATED",C,r,"by",D,"at T",2 if cuts else 1,
                              "second-move core cuts",sorted(cuts.items()),
                              "prior trials",dict(stats),flush=True)
                        return
                    pos={v for v in S.get_model() if v>0}
                    x=sum(1<<j for j in range(n) if j+1 in pos)
                    lits=[j+1 if x>>j&1 else -j-1 for j in range(n)]
                    for em,safe,req,E in es:
                        if not em&x or safe&x: continue  # pass or named reply
                        if not P.solve(assumptions=req+lits):
                            # For this legal E no second reply exists. Block
                            # only those x bits actually used in the UNSAT core.
                            core=P.get_core() or []
                            S.add_clause([-v for v in core if abs(v)<=n])
                            cuts[E]+=1
                            break
                    else:
                        stats['moves surviving independent two-step replies']+=1
                        break
                stats['first-type cuts']+=sum(cuts.values())
    print("d",d,"Q",("fixed" if closed else "extendible"),
          "no elimination in tested moves",dict(stats),"available",len(order),flush=True)

end=monotonic()+278
for closed,d in [(False,0),(False,1),(False,2),(True,3),(True,4),(False,3),(False,4)]:
    run(d,closed,min(end,monotonic()+37))
```
