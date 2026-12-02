```python
from itertools import combinations_with_replacement as cwr
from math import gcd
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

def solve_until(s, deadline, assumptions=()):
    if monotonic() >= deadline:
        return None
    t = Timer(max(.001, deadline-monotonic()), s.interrupt)
    t.start()
    try:
        return s.solve_limited(assumptions=list(assumptions), expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def atmost(F, top, lits, bound):
    if bound < 0:
        F.append([])
    elif bound < len(lits):
        enc = CardEnc.atmost(lits, bound=bound, top_id=top,
                             encoding=EncType.cardnetwrk)
        F.extend(enc.clauses)
        top = max(top, enc.nv)
    return top

def run(H,D,N,seconds):
    start = monotonic()
    stop = start + seconds
    L = N//H
    C = [1 + (i//L)*min(L,D)+(i%L)%D for i in range(N)]
    B = max(C)
    ev, od = C[::2], C[1::2]
    evvars = sorted(set(ev))
    W = 5*N//8+1
    # The paper reports the unrestricted bound at N/2 <= 128. Turn 2
    # independently settled N/2=64. Prop. 2 gives the lower bound on k.
    low, high = W-N//3, 5*N//16

    def edge(a,b,c):
        return tuple(sorted({C[i%N] for i in (a,b,c,a+b,a+c,b+c,a+b+c)}))
    def clauses(edges):
        return [[-v for v in e] for e in sorted(edges,key=lambda e:(len(e),e))]
    even_edges = {edge(a,b,c) for a,b,c in cwr(range(0,N,2),3)}
    # In the odd-extension solver even variables occur only negatively
    # in cube clauses. An UNSAT core therefore rules out every even mask
    # containing that core at the same odd threshold.
    mixed = set()
    for a in range(N):
        for b in range(N):
            if (a|b)&1:
                mixed.add(edge(a,a,b))
                mixed.add(edge(a,3*a,b))
    EF, OF = clauses(even_edges), clauses(mixed)
    print("START",H,D,N,"even cells",len(evvars),"even edges",len(EF),
          "initial mixed edges",len(OF),"k range",(low,high),flush=True)

    def verify(A):
        T=set(A)
        bad=set()
        for a,b in cwr(A,2):
            if (a+b)%N not in T:
                continue
            for c in A:
                if c>=b and (a+c)%N in T and (b+c)%N in T and (a+b+c)%N in T:
                    bad.add(edge(a,b,c))
                    if len(bad)==160:
                        return bad
        return bad

    for k in range(low,high+1):
        end = monotonic()+max(0.,stop-monotonic())/(high+1-k)
        o = W-k
        F = EF.copy()
        top = atmost(F,B,ev,k)
        top = atmost(F,top,[-v for v in ev],len(ev)-k)
        # Entire multiples-of-four subgroup has its known bound.
        top = atmost(F,top,C[::4],5*N//32)
        good = {}
        forbidden = set()
        for x in range(2,N,2):
            pair=tuple(sorted({C[x],C[2*x%N]}))
            g=gcd(x,N)
            cap=(g//2)*(2*(N//g)//3)
            if cap<o:
                forbidden.add(pair)
            else:
                good[pair]=x
        for pair in forbidden:
            F.append([-v for v in pair])
        indicators=[]
        for pair in sorted(good.keys()-forbidden):
            top+=1
            indicators.append(top)
            F.extend([[-top,v] for v in pair])
        # Without an even doubled pair, the layer-count argument in turn 2
        # bounds |A| by W-1.
        F.append(indicators)
        G=OF.copy()
        atmost(G,B,[-v for v in od],len(od)-o)
        cores=lazy=models=0
        result="UNKNOWN"
        with Minisat22(bootstrap_with=F) as master, Minisat22(bootstrap_with=G) as oracle:
            while monotonic()<end:
                ans=solve_until(master,end)
                if ans is False:
                    result="UNSAT"
                    break
                if ans is None:
                    break
                M=set(master.get_model())
                E=[v for v in evvars if v in M]
                assert sum(v in M for v in ev)==k
                models+=1
                while monotonic()<end:
                    ans=solve_until(oracle,end,E)
                    if ans is None:
                        break
                    if ans is False:
                        core=oracle.get_core() or []
                        assert set(core)<=set(E)
                        master.add_clause([-v for v in core])
                        cores+=1
                        break
                    O=set(oracle.get_model())
                    A=[i for i in range(N) if (C[i] in O if i&1 else C[i] in E)]
                    assert len(A)>=W
                    bad=verify(A)
                    if not bad:
                        print("COUNTEREXAMPLE",H,D,N,"size",len(A),
                              "contained generator triples",0,
                              "selected cells (zero-based)",sorted({C[i]-1 for i in A}),
                              "A",A,flush=True)
                        return
                    for e in bad:
                        oracle.add_clause([-v for v in e])
                    lazy+=len(bad)
                if ans is None:
                    break
        print("RESULT",H,D,N,"even size",k,"odd minimum",o,result,
              "master models",models,"UNSAT cores",cores,"lazy edges",lazy,
              "elapsed",round(monotonic()-start,1),flush=True)

for H,D in ((4,24),(1,96)):
    run(H,D,256,134)
```
