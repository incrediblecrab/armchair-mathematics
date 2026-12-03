```python
from itertools import combinations as C, chain
from math import comb
from time import monotonic
from threading import Timer
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()

def rup(F, proof, seconds):
    end = monotonic() + seconds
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

def limited(s, sec):
    timer = Timer(sec, s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

# B is the ordered set of nonstarts in the prefix, U=[p,25].
# In the blue B-by-U matrix call f tagged if it sees a prefix start.
# There are at least t=|A| tagged columns: Q covers all t starts and no
# column can cover two. A tagged column's first blue neighbour is its
# start, so EVERY blue bf in that column has an earlier blue witness af.
# In each untagged column discard its first blue entry if present.
# Now every retained bf has such a witness, including untagged columns.
#
# Count retained entries other than the rightmost retained one in each row.
# If be is such an entry, choose retained bf with e<f. For any other such
# entry ce below it (b<c), c cannot have a blue cd with c<d<e:
# a,f,b,e,c,d would be a blue AP6. Thus all but the topmost nonrightmost
# entry in each column charge a distinct row c with no right blue neighbour
# in B. No row is charged twice, since ce activates that row for later
# columns. The initially inactive rows form a red clique, hence number <=4.
# The last column has no nonrightmost entry. Consequently
#   e_blue(B,U) <= |B| + (|U|-1) + #initially_inactive + #untagged.
#
# Conversely each column has <=10 red neighbours in AP4-free B by the
# 11-vertex K4/AP4 lemma, so contributes >=|B|-10 blue entries.
for n,k in [(8,3),(11,4)]:
    V = range(n)
    E = {ij:i for i,ij in enumerate(C(V,2),1)}
    F = [[-E[ij] for ij in C(X,2)] for X in C(V,k)]
    F += [[E[a,d],E[b,d],E[b,c]] for a,b,c,d in C(V,4)]
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        assert s.solve() is False
        steps = rup(F,s.get_proof(),30)
        assert steps is not None
        print("checked AP4-free core lemma",n,k,"RUP additions",steps,flush=True)

# The 14 bound is also independently implied: any AP4-free 15-set avoiding
# red K5 has blue minimum degree >=4, but at most 2*15-2 blue edges.
assert 15*4//2 > 2*15-2
okay = {}
for p in range(1,23):
    m,u = p-1,26-p
    keep = []
    for t in range(min(4,max(0,m-3))+1):
        b = m-t
        if b>14:
            continue
        lo = u*max(0,b-10)
        hi = b + (u-1) + min(4,b) + (u-t)
        if b==14:
            print("14 nonstarts: (p,starts,suffix,lower,upper) =", (p,t,u,lo,hi))
            assert lo>hi
        if lo<=hi:
            keep.append((t,b,lo,hi))
    okay[p]=keep
print("p with no surviving counts:",[p for p,x in okay.items() if not x],
      "Q placements",sum(comb(25-p,3) for p,x in okay.items() if not x))
print("p=18 surviving (starts,nonstarts,cross lower,cross upper):",okay[18],flush=True)

# Next test all p=18 placements. Keep all K5 clauses. Keep the original
# AP6 clauses on the ordered 13 nonstarts followed by the eight suffix
# vertices. The four named starts are extra vertices with unspecified
# interleaving: SAT of this relaxation is NOT an avoiding colouring.
B = tuple(range(1,14))
U = tuple(range(18,26))
S = tuple(range(14,18))  # labels only, not assumed physically after B
W = B+U
V = tuple(range(1,26))
E = {ij:i for i,ij in enumerate(C(V,2),1)}
base = [[-E[ij] for ij in C(X,2)] for X in C(V,5)]
base.extend([E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]] for a,b,c,d,e,f in C(W,6))
base.extend([E[a,d],E[b,d],E[b,c]] for a,b,c,d in C(B,4))
base.extend([-E[ij] for ij in C(X,2)] for X in C(U[1:],4))
top=len(E)

def fresh():
    global top
    top+=1
    return top

def cap(lits,k,guard=()):
    global top
    if len(lits)<=k:
        return
    cnf=CardEnc.atmost(lits,bound=k,top_id=top,encoding=EncType.seqcounter)
    top=max(top,cnf.nv)
    base.extend([*guard,*c] for c in cnf.clauses)

tag={u:fresh() for u in U}
sink={b:fresh() for b in B}
for b in B:
    right=[E[b,c] for c in B if c>b]
    base.append([sink[b],*[-v for v in right]])
    base.extend([-sink[b],v] for v in right)
cap(list(sink.values()),4)
for f in U:
    col=[E[a,f] for a in S]
    base.append([-tag[f],*[-v for v in col]])
    base.extend([v,tag[f]] for v in col)
    cap([-v for v in col],1)
    for b,c,d,e in C([v for v in W if v<f],4):
        base.append([-tag[f],E[b,f],E[b,e],E[c,e],E[c,d]])

cross=[-E[b,u] for b in B for u in U]
cap(cross,28)
cap(cross+list(tag.values())+[-v for v in sink.values()],2*len(W)-1)

# Any red suffix h-clique has at most 10,7,3 common red neighbours in B
# for h=1,2,3. Encode the joint bounds, not just the column marginals.
for h,k in [(1,10),(2,7),(3,3)]:
    for T in C(U,h):
        guard=[-E[ij] for ij in C(T,2)]
        if h==1:
            cap([E[b,T[0]] for b in B],k)
        else:
            common=[]
            for b in B:
                v=fresh()
                base.append([v,*[-E[b,u] for u in T]])
                common.append(v)
            cap(common,k,guard)

result=Counter()
for T in C(U[1:],3):
    if monotonic()-start>258:
        break
    Q=(18,*T)
    F=base.copy()
    F.extend([E[ij]] for ij in C(Q,2))
    for a,partner in zip(S,Q):
        F.extend([(-1 if u==partner else 1)*E[a,u]] for u in Q)
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans=limited(s,4)
        if ans is False:
            k=rup(F,s.get_proof(),8)
            result['checked' if k is not None else 'unchecked']+=1
            print("p=18 projection UNSAT",Q,"RUP additions",k,flush=True)
        elif ans is True:
            result['projected SAT']+=1
            pos={x for x in s.get_model() if x>0}
            deg=[sum(E[b,u] not in pos for b in B) for u in U]
            nt=sum(v in pos for v in tag.values())
            ns=sum(v in pos for v in sink.values())
            assert min(deg)>=3 and sum(deg)<=13+7+ns+8-nt
            if result['projected SAT']<=5:
                print("p=18 projection SAT only",Q,"column degrees",deg,
                      "tagged",nt,"initially inactive",ns,flush=True)
        else:
            result['unknown']+=1
print("p=18 placements:",dict(result),"untested",35-sum(result.values()),flush=True)
```
