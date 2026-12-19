```python
from itertools import combinations
from math import comb
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)

def circuit(n):
    E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
    gates = []
    top = len(E)
    # 0 denotes false. Each product joins edge-disjoint path pieces.
    def g(a,b,mul):
        nonlocal top
        if not a or not b:
            return 0 if mul else a or b
        top += 1
        gates.append((top,a,b,mul))
        return top
    outside, inside = {}, {}
    for j in range(n):
        prior = 0
        for b in range(j):
            outside[b,j] = g(prior,E[b,j],True)
            prior = g(prior,E[b,j],False)
    for c in range(n):
        prior = 0
        for e in range(c+1,n):
            inside[c,e] = g(prior,E[c,e],True)
            prior = g(prior,E[c,e],False)
    Outer = {}
    for b in range(n):
        seen = 0
        for e in reversed(range(b+1,n)):
            Outer[b,e] = seen
            seen = g(seen,outside[b,e],False)
    root = 0
    for e in range(n):
        seen = 0
        for b in reversed(range(e)):
            term = g(E[b,e],g(Outer[b,e],seen,True),True)
            root = g(root,term,False)
            seen = g(seen,inside[b,e],False)
    forward = gates[:]
    one = top+1
    top += 1
    # Reverse circuit: D[x] is true iff one of the path monomials
    # containing x has its four other edges blue. Maximality is w.l.o.g.
    D = {root:one}
    for v,a,b,mul in reversed(forward):
        d = D.get(v,0)
        if not d: continue
        for x,y in ((a,b),(b,a)):
            D[x] = g(D.get(x,0),g(d,y,True) if mul else d,False)
    return E,gates,root,D,one,top

def audit(n,k,mask):
    B = {p for t,p in enumerate(combinations(range(n),2)) if not(mask>>t&1)}
    K = sum(all(p not in B for p in combinations(A,2)) for A in combinations(range(n),k))
    P = sum(all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(range(n),6))
    print("DIRECT",n,k,hex(mask),K,"/",comb(n,k),P,"/",comb(n,6),flush=True)
    assert K==P==0

def test_derivative(n,mask):
    E,G,r,D,one,_ = circuit(n)
    val = {v:not(mask>>(v-1)&1) for v in E.values()}
    val.update({0:False,one:True})
    for v,a,b,mul in G:
        val[v] = (val[a] and val[b]) if mul else (val[a] or val[b])
    critical = set()
    count = 0
    for a,b,c,d,e,f in combinations(range(n),6):
        es = [E[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))]
        missing = [v for v in es if not val[v]]
        if not missing:
            count += 1
            critical.update(es)
        elif len(missing)==1:
            critical.update(missing)
    assert val[r]==bool(count)
    assert critical == {v for v in E.values() if val[D.get(v,0)]}
    print("exact derivative audit",n,"paths",count,"critical edges",len(critical),
          "safe red-to-blue flips",sum(not val[v] and v not in critical for v in E.values()),flush=True)
test_derivative(25,seed)

def make(n,k,prev):
    E,G,r,D,one,top = circuit(n)
    C = [[one],[-r]]
    for v,a,b,mul in G:
        if mul: C.extend(([-v,a],[-v,b],[v,-a,-b]))
        else: C.extend(([v,-a],[v,-b],[-v,a,b]))
    C.extend([v,D[v]] if v in D else [v] for v in E.values())
    C.extend([E[p] for p in combinations(A,2)] for A in combinations(range(n),k))
    if prev is not None:
        delta = n-prev
        low = []
        for i in range(n):
            xs = [E[min(i,j),max(i,j)] for j in range(n) if j!=i]
            card = CardEnc.atleast(xs,bound=delta,top_id=top,encoding=EncType.seqcounter)
            top = max(top,card.nv)
            C.extend(card.clauses)
            if (delta+1)*n > 2*(4*n-10):
                top += 1
                t = top
                low.append(t)
                card = CardEnc.atmost(xs,bound=delta,top_id=top,encoding=EncType.seqcounter)
                top = max(top,card.nv)
                C.extend([-t,*cl] for cl in card.clauses)
        if low: C.append(low)
    return E,C,top

def replay(C,proof,deadline):
    with Solver(name="m22",bootstrap_with=C) as chk:
        for i,line in enumerate(proof):
            if i%500==0 and monotonic()>deadline: return False,("deadline",i)
            if line.startswith("d"): continue
            cl = list(map(int,line.split()))
            if not cl or cl.pop()!=0: return False,("syntax",i)
            ok,_ = chk.propagate(assumptions=[-x for x in cl])
            if ok: return False,("not RUP",i)
            if not cl: return True,("checked empty clause",i+1)
            chk.add_clause(cl)
    return False,("missing empty clause",len(proof))

def run(n,k,prev,hint,seconds):
    E,C,nv = make(n,k,prev)
    print("maximal AP-free instance",n,k,"vars",nv,"clauses",len(C),
          "minimum blue degree",n-prev if prev else None,flush=True)
    limit = min(start+267,monotonic()+seconds)
    for name in ("cadical153","g4"):
        if monotonic()>=limit: break
        try:
            s = Solver(name=name,bootstrap_with=C,with_proof=True)
        except (ImportError,NotImplementedError):
            continue
        with s:
            if hint is not None:
                s.set_phases([-v if hint>>(v-1)&1 else v for v in E.values()])
            began = monotonic()
            if name=="g4":
                timer = Timer(max(.05,limit-monotonic()),s.interrupt)
                timer.start()
                try:
                    ans = s.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
            else:
                end = began + .59*(limit-began)
                ans = None
                while ans is None and monotonic()<end:
                    s.conf_budget(18000)
                    ans = s.solve_limited()
            print(name,n,k,"answer",ans,"conflicts",s.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-began,2),flush=True)
            if ans is True:
                pos = set(s.get_model())
                m = sum(1<<(v-1) for v in E.values() if v not in pos)
                audit(n,k,m)
                return "SAT",m
            if ans is False:
                proof = s.get_proof()
                checked,where = replay(C,proof,min(start+286,monotonic()+30))
                print("proof records",len(proof),where,flush=True)
                if checked: return "CHECKED",None
    return "UNKNOWN",None

# The checked 13-vertex K3 upper bound gives delta >= 6 at (19,4).
# A 6-vertex blue AP-free graph or larger has <=4n-10 blue edges:
# peel column minima, row maxima, column minima, row maxima; anything
# surviving extends outward four times. Hence at n=19 some degree is <=6.
sub,_ = run(19,4,13,None,82)
ans,m = run(25,5,19 if sub=="CHECKED" else None,seed,161)
if ans=="SAT":
    red = {p for t,p in enumerate(combinations(range(25),2)) if m>>t&1}
    hint = sum(1<<t for t,p in enumerate(combinations(range(26),2)) if p in red or p[1]==25)
    run(26,5,19 if sub=="CHECKED" else None,hint,max(1,start+265-monotonic()))
elif ans=="CHECKED":
    m12 = int("55295ebbc1a0570",16)
    red = {p for t,p in enumerate(combinations(range(12),2)) if m12>>t&1}
    m24 = sum(1<<t for t,(i,j) in enumerate(combinations(range(24),2))
              if i//12!=j//12 or (i%12,j%12) in red)
    audit(24,5,m24)
```
