```python
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)

# Rank a blue cell (i,j) by the longest alternating staircase of
# blue EDGES ending there, starting with a downward step in a column.
# Along a row leftwards or column downwards ranks cannot decrease:
# a step in the same direction as the preceding one replaces the last
# edge; a step in the other direction extends the staircase.
# Equality is forbidden down a column at odd rank, left along a row at
# even rank. Conversely these pair constraints force ranks >=1,2,3,4,5
# on the five successive edges of any AP6. This is an exact encoding.
def ranks(n,red):
    col = [1]*n
    out = {}
    for i in range(n):
        row = 1
        for j in reversed(range(i+1,n)):
            if (i,j) in red: continue
            r = max(row,col[j])
            out[i,j] = r
            row = r + int(r%2==0)
            col[j] = r + r%2
    return out

pairs6 = list(combinations(range(6),2))
path6 = {(0,5),(1,5),(1,4),(2,4),(2,3)}
for bits in range(1<<15):
    red = {p for t,p in enumerate(pairs6) if bits>>t&1}
    assert (max(ranks(6,red).values(),default=0)>=5)==red.isdisjoint(path6)
print("rank characterization agrees on all 32768 six-vertex colorings",flush=True)

def build(n,delta,exact):
    E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
    C = [[E[p] for p in combinations(A,2)] for A in combinations(range(n),5)]
    top = len(E)
    T, slots = {},{}
    for (i,j),v in E.items():
        labels = []
        for r in range(1,5):
            if i<r//2 or n-1-j<(r-1)//2: continue
            top+=1
            T[i,j,r] = top
            labels.append(top)
            slots.setdefault((r,j if r%2 else i),[]).append(top)
            C.append([-top,v])
        C.append([-v,*labels])
        C.extend([-a,-b] for a,b in combinations(labels,2))
    for a,b,c in combinations(range(n),3):
        for p,q,strict_parity in (((a,c),(b,c),1),((a,c),(a,b),0)):
            for r in range(1,5):
                x = T.get((*p,r))
                if not x: continue
                for s in range(1,r+int(r%2==strict_parity)):
                    y = T.get((*q,s))
                    if y: C.append([-x,-y])
    assert len(slots)==4*n-10
    empty = []
    for xs in slots.values():
        top+=1
        empty.append(top)
        C.append([top,*xs])
        C.extend([-top,-x] for x in xs)
    def card(xs,k,lower,condition=0):
        nonlocal top
        enc = (CardEnc.atleast if lower else CardEnc.atmost)(
            xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend(([-condition]+list(cl) if condition else cl) for cl in enc.clauses)
    deficit = len(slots)-(n*delta+1)//2
    card(empty,deficit,False)
    low = []
    for i in range(n):
        xs = [E[min(i,j),max(i,j)] for j in range(n) if j!=i]
        card(xs,delta,True)
        if exact:
            top+=1
            low.append(top)
            card(xs,delta,False,top)
    if low: C.append(low)
    return E,T,C,empty

def audit(n,m):
    red = {p for t,p in enumerate(combinations(range(n),2)) if m>>t&1}
    K = sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5))
    P = sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(range(n),6))
    print("DIRECT",n,hex(m),"red K5",K,"/",comb(n,5),"blue AP6",P,"/",comb(n,6),flush=True)
    assert K==P==0

def replay(C,proof,deadline):
    with Solver(name="m22",bootstrap_with=C) as ch:
        for i,line in enumerate(proof):
            if i%500==0 and monotonic()>deadline: return False
            if line.startswith("d"): continue
            cl=list(map(int,line.split()))
            if not cl or cl.pop()!=0: return False
            ok,_=ch.propagate(assumptions=[-x for x in cl])
            if ok: return False
            if not cl: return True
            ch.add_clause(cl)
    return False

def run(n,delta,exact,hint,seconds):
    E,T,C,empty = build(n,delta,exact)
    red = {p for p,v in E.items() if hint>>(v-1)&1}
    # For seed phases use an AP-free graph, not the almost-model with
    # one invalid path. These phases never restrict a solver variable.
    if n==25: red.add((7,21))
    R = ranks(n,red)
    phases = [(-v if p in red else v) for p,v in E.items()]
    phases.extend(v if R.get((i,j))==r else -v for (i,j,r),v in T.items())
    phases.extend(-v for v in empty)
    end = min(start+266,monotonic()+seconds)
    print("instance",n,"degree",delta,"exact",exact,"clauses",len(C),
          "ranked edge slots",len(empty),"max missing slots",len(empty)-(n*delta+1)//2,flush=True)
    for name in ("cadical153","g4"):
        if monotonic()>=end: break
        with Solver(name=name,bootstrap_with=C,with_proof=True) as S:
            S.set_phases(phases)
            ans = None
            if name=="cadical153":
                subend=monotonic()+.53*(end-monotonic())
                while ans is None and monotonic()<subend:
                    S.conf_budget(18000)
                    ans=S.solve_limited()
            else:
                timer=Timer(max(.05,end-monotonic()),S.interrupt)
                timer.start()
                try: ans=S.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
            print(name,n,delta,ans,S.accum_stats()["conflicts"],flush=True)
            if ans is True:
                pos=set(S.get_model())
                m=sum(1<<(v-1) for v in E.values() if v not in pos)
                audit(n,m)
                return "SAT",m
            if ans is False:
                proof=S.get_proof()
                checked=replay(C,proof,min(start+287,monotonic()+37))
                print("RUP replay",checked,"records",len(proof),flush=True)
                if checked: return "CHECKED",None
    return "UNKNOWN",None

a,m = run(25,7,False,seed,119)
if m is None:
    b,m = run(25,6,True,seed,119)
    print("disjoint exhaustive cases >=7 and =6:",a,b,flush=True)
if m is not None:
    oldred = {p for t,p in enumerate(combinations(range(25),2)) if m>>t&1}
    hint = sum(1<<t for t,p in enumerate(combinations(range(26),2)) if p in oldred or p[1]==25)
    run(26,7,False,hint,max(1,start+264-monotonic()))
```
