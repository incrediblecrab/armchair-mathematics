```python
from itertools import combinations as C, chain
from collections import Counter
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Solver

begin = monotonic()

def limited(s, sec):
    t = Timer(max(.01, sec), s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def rup(F, proof, sec):
    end = monotonic() + sec
    k = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if k % 128 == 0 and monotonic() > end:
                return None
            row = list(map(int, line.split()))
            assert row[-1] == 0
            c = row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return None
            k += 1
            if not c:
                return k
            s.add_clause(c)

# Work on the opposite end of the same maximal-minimum-Q split.
# T=(p,25] is red-K4-free. Write a 1 at each exceptional vertex f of T
# with NO blue neighbour in [1,p]. Everywhere else a blue configuration
# bf,be,ce,cd (b<c<d<e<f in T) is impossible: its outer edge af is
# supplied by the prefix. This remains true in every subsequence of T.
# If [1,p] contains a red h-clique, the exceptions avoid red K_(5-h).
#
# For ANY red neighbourhood inside T we consequently need an ordered
# red-triangle-free graph with a specified exception word. Compute its
# feasibility table. The first four exception bits cannot affect the
# truncated AP5 test. At length 13 even the all-exception case is
# impossible: each red degree is <=5 (else a blue K6), giving >=46 blue
# edges, above the AP6 peeling bound 42. A longer neighbourhood is
# impossible by restriction. Unknown cells are deliberately allowed.
def drop(m,i):
    return (m & ((1<<i)-1)) | ((m>>(i+1))<<i)

def core(n):
    V=tuple(range(n))
    E={ab:i for i,ab in enumerate(C(V,2),1)}
    F=[[-E[ab] for ab in C(T,2)] for T in C(V,3)]
    F += [[E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]] for a,b,c,d,e,f in C(V,6)]
    trunc=[[] for _ in V]
    for b,c,d,e,f in C(V,5):
        trunc[f].append([E[b,f],E[b,e],E[c,e],E[c,d]])
    return F,trunc,E

possible=[np.ones(1,dtype=bool)]
for n in range(1,13):
    F0,trunc,E=core(n)
    good=np.ones(1<<n,dtype=bool)
    knownsat=[]
    knownbad=[]
    hist=Counter()
    steps=0
    effective=max(0,n-4)
    for m in sorted(range(1<<effective),key=lambda x:(x.bit_count(),x)):
        # The low four bits are irrelevant in this graph. Set them to 1
        # when testing hereditary exclusions; any such exclusion is sound.
        w=(m<<4)|((1<<min(4,n))-1)
        if any(not possible[-1][drop(w,i)] for i in range(n)):
            bad=True
            hist['hereditary UNSAT']+=1
        elif any((a&m)==a for a in knownsat):
            bad=False
            hist['monotone SAT']+=1
        elif any((b&m)==m for b in knownbad):
            bad=True
            hist['monotone UNSAT']+=1
        else:
            F=F0+[c for f in range(4,n) if not(w>>f&1) for c in trunc[f]]
            with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
                ans=limited(s,.65 if monotonic()-begin<115 else .05)
                if ans is True:
                    pos={v for v in s.get_model() if v>0}
                    assert all(any((v in pos if v>0 else -v not in pos) for v in c)
                               for c in F)
                    knownsat.append(m)
                    hist['verified SAT']+=1
                    bad=False
                elif ans is False:
                    k=rup(F,s.get_proof(),2)
                    bad=k is not None
                    if bad:
                        knownbad.append(m)
                        steps+=k
                    hist['RUP UNSAT' if bad else 'unchecked']+=1
                else:
                    bad=False
                    hist['unknown']+=1
        if bad:
            lo=m<<4
            good[lo:min(1<<n,lo+16)]=False
    possible.append(good)
    if n>=8:
        counts=Counter(int(w).bit_count() for w in np.flatnonzero(good))
        print("triangle-free neighbourhood length",n,"allowed exception masks",int(good.sum()),
              "minimum exceptions",min(counts,default=None),"tests",dict(hist),
              "checked additions",steps,flush=True)

# For each word w, longest admissible red-neighbour subsequence, also
# with caps of five or zero exceptions in the subsequence. If v is
# exceptional and h=2, its red neighbours among the exceptions form a
# blue clique (at most five); for h=3 it has NO red exceptional neighbours.
# Vectorized DP maximizes over *all* one-vertex deletions, not only
# contiguous substrings. Lax cells in the SAT table yield upper bounds.
prev=np.zeros((3,1),dtype=np.int16)
hered={h:np.ones(1,dtype=bool) for h in (2,3,4)}
survivors={}
for n in range(1,20):
    masks=np.arange(1<<n,dtype=np.int32)
    pc=np.zeros(len(masks),dtype=np.int16)
    for i in range(n):
        pc+=(masks>>i)&1
    curr=np.zeros((3,len(masks)),dtype=np.int16)
    redsum={h:np.zeros(len(masks),dtype=np.int16) for h in hered}
    feasible={h:np.ones(len(masks),dtype=bool) for h in hered}
    for i in range(n):
        d=(masks&((1<<i)-1))|((masks>>(i+1))<<i)
        isexception=(masks>>i)&1
        for j in range(3):
            np.maximum(curr[j],prev[j,d],out=curr[j])
        for h in hered:
            feasible[h]&=hered[h][d]
            special=1 if h==2 else 2
            redsum[h]+=np.where(isexception,prev[special,d],prev[0,d])
    if n<=12:
        for j,cap in enumerate((12,5,0)):
            curr[j,possible[n] & (pc<=cap)]=n
    # In the first peeling pass only the exceptional columns require an
    # edge deletion; the other three passes remove at most n-1,n-2,n-3.
    # This upper bound and the original four-pass bound both apply.
    emax=np.minimum(sum(max(n-i,0) for i in range(1,5)),
                    pc-(masks&1)+sum(max(n-i,0) for i in range(1,4)))
    for h in hered:
        feasible[h]&=(pc<={2:12,3:5,4:0}[h])
        feasible[h]&=(n*(n-1)-redsum[h]<=2*emax)
        hered[h]=feasible[h]
        ids=np.flatnonzero(feasible[h])
        if n>=13:
            vals=pc[ids]
            print("p",25-n,"suffix size",n,"prefix red clique",h,"remaining words",len(ids),
                  "exception range",(int(vals.min()),int(vals.max())) if len(ids) else None,
                  flush=True)
            survivors[n,h]=ids
    prev=curr

# For the strongest nonempty small-p classes with >=3 prefix clique,
# test the surviving exception words as ordered suffix projections.
# Retain a whole prefix red triangle before T, not just its cardinality.
# An exception must be red to all three. For every NONexception the
# earlier blue witness may be a deleted prefix vertex, so use truncated
# AP5 clauses, not a requirement to hit this particular triangle.
# These instances do not yet place Q; UNSAT covers every Q at this p.
def projected(n,h):
    T=tuple(range(h,h+n))
    P=tuple(range(h))
    V=P+T
    E={ab:i for i,ab in enumerate(C(V,2),1)}
    base=[[E[a,b]] for a,b in C(P,2)]
    base.extend([-E[ab] for ab in C(t,2)] for t in C(T,4))
    base.extend([-E[ab] for ab in C(t,2)] for t in C(V,5))
    base.extend([E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]] for a,b,c,d,e,f in C(V,6))
    ex={v:len(E)+i+1 for i,v in enumerate(T)}
    for f in T:
        for a in P:
            base.append([-ex[f],E[a,f]])
    for b,c,d,e,f in C(T,5):
        base.append([ex[f],E[b,f],E[b,e],E[c,e],E[c,d]])
    return base,ex,E,V

for h in (4,3):
    nonempty=[n for n in range(13,20) if len(survivors[n,h])]
    if not nonempty:
        continue
    n=max(nonempty)
    F0,ex,E,V=projected(n,h)
    ws=sorted(map(int,survivors[n,h]),key=lambda w:(w.bit_count(),w))
    hist=Counter()
    proved=[]
    sample=None
    for w in ws[:40]:
        if monotonic()-begin>257:
            break
        F=F0+[[z if w>>i&1 else -z] for i,z in enumerate(ex.values())]
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            ans=limited(s,1.3)
            if ans is True:
                pos={z for z in s.get_model() if z>0}
                assert all(any((z in pos if z>0 else -z not in pos) for z in c) for c in F)
                red={ab for ab,z in E.items() if z in pos}
                counts=(sum(all(ab in red for ab in C(t,2)) for t in C(V,5)),
                        sum(not any(ab in red for ab in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                            for a,b,c,d,e,f in C(V,6)))
                assert counts==(0,0)
                if sample is None:
                    sample=(hex(w),hex(sum(1<<(z-1) for ab,z in E.items() if ab in red)),counts)
                hist['projection SAT']+=1
            elif ans is False:
                k=rup(F,s.get_proof(),2.5)
                hist['checked UNSAT' if k is not None else 'unchecked']+=1
                if k is not None:
                    proved.append((hex(w),k))
            else:
                hist['unknown']+=1
    print("prefix clique",h,"suffix length",n,"projected inventory",dict(hist),
          "untested",len(ws)-sum(hist.values()),"checked exclusions",proved,
          "sample (exception mask, red mask, K5/AP6 counts)",sample,flush=True)
```
