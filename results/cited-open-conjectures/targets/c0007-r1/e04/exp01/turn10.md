```python
from itertools import combinations as C, permutations, chain
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self):
        self.F = []
        self.n = 0
    def var(self):
        self.n += 1
        return self.n
    def add(self,*xs):
        if not any(x is True for x in xs):
            self.F.append([x for x in xs if x is not False])
    def OR(self,xs):
        xs = list(xs)
        if any(x is True for x in xs):
            return True
        xs = [x for x in xs if x is not False]
        if len(xs)<2:
            return xs[0] if xs else False
        z=self.var()
        self.add(-z,*xs)
        for x in xs:
            self.add(neg(x),z)
        return z
    def AND(self,xs):
        return neg(self.OR(neg(x) for x in xs))
    def cap(self,xs,k,guard=False):
        xs=list(xs)
        k-=sum(x is True for x in xs)
        xs=[x for x in xs if type(x) is not bool]
        if k<0:
            self.add(guard)
        elif k<len(xs):
            f=CardEnc.atmost(xs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,f.nv)
            for c in f.clauses:
                self.add(guard,*c)

def solve(s,sec,assumptions=()):
    timer=Timer(max(.01,sec),s.interrupt)
    timer.daemon=True
    timer.start()
    try:
        return s.solve_limited(assumptions=list(assumptions),expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def check(F,proof,seconds):
    end=monotonic()+seconds
    k=0
    with Solver(name='m22',bootstrap_with=F) as chk:
        for line in chain(proof,['0']):
            if line.startswith('d'):
                continue
            if k%128==0 and monotonic()>end:
                return 'checker timeout',k
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if chk.propagate(assumptions=[-x for x in c])[0]:
                return 'not RUP',k
            k+=1
            if not c:
                return 'checked',k
            chk.add_clause(c)
    raise AssertionError

# Remaining p=18 case: cut 27, four tagged gates and one dirty nonlast
# column. Of 27 blue entries discard the top one in each of four extras.
# The resulting 23 retained entries use at most 13 row-rightmost slots,
# six topmost nonrightmost slots (one per clean nonlast column), and
# four charged slots. Thus every slot is used. Each charged entry is
# the first suffix hit of a different sink of the AP4-free nonstart set B.
#
# Stronger equality condition: below ANY active be (blue, with later
# retained bf), every blue ce, c>b, has to be the FIRST suffix hit of a
# sink c; otherwise a,f,b,e,c,d is a blue AP6. All four sinks are already
# charged at their first hits, so each such ce must itself be a CHARGED
# nonrightmost retained entry. In particular NO discarded entry can be
# active: its column would need a free topmost nonrightmost retained
# entry below it, which would then also have to be charged.
B=tuple(range(13))
U=tuple(range(13,21))
W=B+U

def build(Q):
    h=CNF()
    X=tuple(u for u in U if u not in Q)
    E={}
    for a,b in C(W,2):
        E[a,b]=False if a in Q and b in Q else h.var()  # true = blue
    def blue(a,b):
        return E[min(a,b),max(a,b)]
    for T in C(U,4):
        if T!=Q:
            h.add(*(blue(a,b) for a,b in C(T,2)))  # untagged extras miss all starts
    for T in C(X,3):
        h.add(*(blue(a,b) for a,b in C(T,2)))
    for b,c,d,e,f in C(U,5):
        h.add(*(neg(blue(i,j)) for i,j in ((b,f),(b,e),(c,e),(c,d))))
    dirty={e:h.OR(h.AND((blue(c,d),blue(c,e))) for c,d in C(U[:U.index(e)],2))
           for e in U[:-1]}
    h.add(*dirty.values())
    h.cap(dirty.values(),1)

    ret={}
    for u in U:
        earlier=(u in Q)
        for b in B:
            ret[b,u]=h.AND((earlier,blue(b,u)))
            earlier=h.OR((earlier,blue(b,u)))
        h.cap([neg(blue(b,u)) for b in B],10)
    sink={b:neg(h.OR(blue(b,c) for c in B if c>b)) for b in B}
    h.cap(sink.values(),4)
    h.cap([neg(v) for v in sink.values()],9)
    for u in U:
        h.add(*(h.AND((sink[b],blue(b,u))) for b in B))
    for b in B:
        h.add(*(ret[b,u] for u in U))
        h.add(*(blue(b,q) for q in Q))
    charged={b:[] for b in B}
    for e in U[:-1]:
        above=False
        for b in B:
            later=h.OR(ret[b,f] for f in U if f>e)
            active=h.AND((blue(b,e),later))
            h.add(neg(active),ret[b,e])
            h.add(neg(active),neg(dirty[e]))
            charge=h.AND((above,blue(b,e)))
            charged[b].append(charge)
            h.add(neg(charge),active)
            h.add(neg(charge),sink[b])
            for u in U:
                if u<e:
                    h.add(neg(charge),neg(blue(b,u)))
            above=h.OR((above,active))
        h.add(dirty[e],above)
    for b in B:
        h.add(neg(sink[b]),*charged[b])

    # The cut has only three edges above the eight column minima of three.
    # Record their distribution; avoid a large cardinality encoding on 104
    # individual edges. Every edge assignment has its true surplus vector.
    plus={u:[h.var() for i in range(3)] for u in U}
    for u,ls in plus.items():
        h.add(-ls[2],ls[1]); h.add(-ls[1],ls[0])
        h.cap([blue(b,u) for b in B]+[-v for v in ls],6)
    h.cap([v for ls in plus.values() for v in ls],3)
    h.cap([-v for q in Q for v in plus[q]],10)
    for T in C(U,2):
        h.cap([h.AND(neg(blue(b,u)) for u in T) for b in B],7,blue(*T))
    for T in C(U,3):
        guard=h.OR(blue(a,b) for a,b in C(T,2))
        common=[h.AND(neg(blue(b,u)) for u in T) for b in B]
        h.cap(common,3,guard)
        # Common red neighbours of a red triple form a blue clique.
        # Each gate omitted from T supplies its paired start, red to T.
        others=[h.AND(neg(blue(v,u)) for u in T) for v in U if v not in T]
        h.cap(common+others,5-len(set(Q)-set(T)),guard)

    # Keep K5 clauses on this ordered 21-vertex projection and forbid AP4
    # in B. AP6 on W is enforced by the matrix rules: with 0 or 1 vertex
    # in B use the reverse AP5 suffix clauses; with 2 use dirty; with
    # 3 or 4 use the charge rules; with >=5 use the AP4-free prefix.
    for T in C(W,5):
        h.add(*(blue(a,b) for a,b in C(T,2)))
    for a,b,c,d in C(B,4):
        h.add(neg(blue(a,d)),neg(blue(b,d)),neg(blue(b,c)))

    # Optional starts need not be interleaved to use this consequence:
    # singleton B rows of a gate form a blue clique with that gate AND its
    # start. Each singleton except the last is a nonsink. If a red triple
    # in the suffix misses a B row and a start, they too are forced blue.
    for q in Q:
        single=[h.AND(neg(blue(b,r)) for r in Q if r!=q) for b in B]
        h.cap(single,3)
        for i,j in C(B,2):
            h.add(neg(single[i]),neg(single[j]),blue(i,j))
            h.add(neg(single[i]),neg(single[j]),neg(sink[i]))
    return h.F,E,dirty

def verify(E,model,Q):
    pos={v for v in model if v>0}
    def blue(a,b):
        v=E[a,b]
        return v is True or (type(v) is int and v in pos)
    k5=sum(not any(blue(a,b) for a,b in C(T,2)) for T in C(W,5))
    ap6=sum(all(blue(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in C(W,6))
    ap4=sum(blue(a,d) and blue(b,d) and blue(b,c) for a,b,c,d in C(B,4))
    cut=sum(blue(b,u) for b in B for u in U)
    assert (k5,ap6,ap4,cut)==(0,0,0,27)
    mask=sum(1<<i for i,(a,b) in enumerate(C(W,2)) if not blue(a,b))
    return hex(mask),[sum(blue(b,u) for b in B) for u in U]

Qs=[Q for Q in C(U,4) if Q[0]==13 and Q!=(13,18,19,20)]
remaining=[]
totals=Counter()
proofsteps=0
for Q in Qs:
    if monotonic()-start>225:
        remaining.append((Q,None))
        continue
    F,E,dirty=build(Q)
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans=solve(s,2.4)
        if ans is False:
            status,k=check(F,s.get_proof(),4)
            if status=='checked':
                totals[status]+=1
                proofsteps+=k
                continue
            totals[status]+=1
        elif ans is True:
            mask,deg=verify(E,s.get_model(),Q)
            totals['projected SAT']+=1
            print("21-vertex projection only; Q",tuple(q+5 for q in Q),
                  "degrees",deg,"red mask",mask,flush=True)
            remaining.append((Q,'sat'))
            continue
        else:
            totals['solver timeout']+=1
    remaining.append((Q,None))
print("whole-placement tests",dict(totals),"checked RUP additions",proofsteps,
      "remaining Q",[tuple(q+5 for q in Q) for Q,_ in remaining],
      "elapsed",round(monotonic()-start,1),flush=True)

# Split unresolved placements by dirty column. A fixed impossible dirty
# literal needs no solver run. Recheck each nontrivial UNSAT with its
# assumption as an ordinary unit, independently of any incremental search.
covered=[]
partial=[]
for Q,status in remaining:
    if status=='sat' or monotonic()-start>258:
        continue
    F,E,dirty=build(Q)
    eliminated=[]
    for e,v in dirty.items():
        if v is False:
            eliminated.append(e)
            continue
        if monotonic()-start>260:
            break
        f=F+[[v]]
        with Solver(name='g4',bootstrap_with=f,with_proof=True) as s:
            ans=solve(s,1.3)
            if ans is False:
                verdict,k=check(f,s.get_proof(),3)
                if verdict=='checked':
                    eliminated.append(e)
                    proofsteps+=k
            elif ans is True:
                print("fixed dirty projection SAT",tuple(q+5 for q in Q),e+5,
                      verify(E,s.get_model(),Q),flush=True)
                break
    if len(eliminated)==len(dirty):
        covered.append(tuple(q+5 for q in Q))
    elif any(dirty[e] is not False for e in eliminated):
        partial.append((tuple(q+5 for q in Q),[e+5 for e in eliminated if dirty[e] is not False]))
print("additional completely excluded Q",covered,"partial dirty exclusions",partial,
      "cumulative checked RUP additions",proofsteps,flush=True)
```
