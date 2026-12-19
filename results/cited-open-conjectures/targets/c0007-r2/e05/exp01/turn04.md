```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# Split each 211 branch into saturated and augmentable. In an augmentable
# branch adding a blue edge preserves K5 avoidance and max red degree <=17,
# and gives an object in the 210 search (possibly with a different root).
# At 210 saturation is compulsory. Compute saturation exactly, not by
# testing single-edge changes to a particular candidate.
n=25
V=range(1,n+1)
pairs=list(combinations(V,2))
P=IDPool()
B={ab:P.id() for ab in pairs}
F=P.id()
C=[[-F]]
def OR(*xs):
    xs=tuple(dict.fromkeys(x for x in xs if x!=F))
    if not xs: return F
    if -F in xs: return -F
    if len(xs)==1: return xs[0]
    z=P.id()
    C.append([-z,*xs])
    C.extend([[z,-x] for x in xs])
    return z
def AND(*xs):
    return -OR(*(-x for x in xs))
def am(xs,k):
    if k<len(xs):
        C.extend(CardEnc.atmost(xs,bound=k,vpool=P).clauses)

# An AP6 is a five-cell staircase: down a column, left along a row,
# down a column, left along a row. At each cell store exact witnesses
# for its prefix and suffix EXCLUDING the cell. Witnesses concatenate:
# the prefix lies outside [i,j] and the suffix lies inside [i,j].
def sweep(A,col,reverse):
    out={}
    for v in V:
        seq=[(u,v) for u in range(1,v)] if col else [(v,u) for u in range(v+1,n+1)]
        prev=F
        for ij in (reversed(seq) if reverse else seq):
            out[ij],prev=prev,OR(prev,A[ij])
    return out
pref=[dict.fromkeys(pairs,-F)]
suff=[None]*4+[dict.fromkeys(pairs,-F)]
for r in range(4):
    pref.append(sweep({ij:AND(B[ij],pref[r][ij]) for ij in pairs},
                      r%2==0,r%2==1))
for r in reversed(range(4)):
    suff[r]=sweep({ij:AND(B[ij],suff[r+1][ij]) for ij in pairs},
                  r%2==0,r%2==0)
fillable={}
for ij in pairs:
    W=[AND(pref[r][ij],suff[r][ij]) for r in range(5)]
    for w in W: C.append([-B[ij],-w])
    fillable[ij]=AND(-B[ij],-OR(*W))
sat=P.id()
for x in fillable.values(): C.append([-sat,-x])

# Independent six-subset computation: red "safe" edges can always be filled.
used=set()
for a,b,c,d,e,f in combinations(V,6):
    used.update(((a,f),(b,f),(b,e),(c,e),(c,d)))
safe=sorted(set(pairs)-used)
assert all(fillable[ij]==-B[ij] for ij in safe)
print('edges in zero AP6 embeddings:',safe,flush=True)

slots={}
def tree(A,w='',prior=F):
    if len(w)==4:
        C.extend([[-x] for x in A.values()])
        return
    for ch in 'OI':
        word=w+ch
        odd=w.count(ch)%2==0
        col=odd if ch=='O' else not odd
        groups={}
        for ij in A: groups.setdefault(ij[int(col)],[]).append(ij)
        T={}; N={}
        for v,ls in groups.items():
            prev=F
            for ij in sorted(ls,reverse=not odd):
                if prev!=F: N[ij]=AND(A[ij],prev)
                prev=OR(prev,A[ij])
            T[v]=prev
        assert len(T)==n-len(word)
        slots[word]=T
        m=[-z for z in T.values()]
        am(m+([] if prior==F else [prior]),1)
        tree(N,word,OR(prior,*m))
tree(B)
out={(r,v):x for r in range(1,5) for v,x in slots['O'*r].items()}
inn={(r,v):x for r in range(1,5) for v,x in slots['I'*r].items()}
def hole(T,k): return [(-x if k==kk else x) for kk,x in T.items()]

# One small global degree counter. Unary sorting levels use only positive
# blue-edge inputs (no signed sentinels in the PySAT cardinality calls).
delta=[]
for i in V:
    xs=[B[ij] for ij in pairs if i in ij]
    extra=[P.id() for j in range(5)]
    ys=xs+[-x for x in extra]
    am(ys,12); am([-y for y in ys],len(ys)-12)
    C.extend([[-b,a] for a,b in zip(extra,extra[1:])])
    delta+=extra
am(delta,5)
m211=P.id()
ix=len(C); am(delta,3)
for c in C[ix:]: c.append(-m211)
relax_end=len(C)
C.extend([[B[ab] for ab in combinations(q,2)] for q in combinations(V,5)])
base=len(C)
ss={7:'111122223444458889ace',11:'11112222344445889aacc',15:'111122223444568889acc'}

def template(s):
    M=Counter([int(h,16) for h in s]+[16,17,18,19])
    Y={(i,t):P.id() for i in V for t in M}
    for i in V:
        xs=[Y[i,t] for t in M]
        C.append(xs)
        am(xs,1)
    for t,k in M.items():
        xs=[Y[i,t] for i in V]
        am(xs,k); am([-x for x in xs],25-k)
    Z={(i,h):OR(*(Y[i,t] for t in M if t<16 and t>>h&1)) for i in V for h in range(4)}
    for ij,x in B.items():
        i,j=ij
        for a,b in ((i,j),(j,i)):
            for h in range(4):
                y=Y[a,16+h]; z=Z[b,h]
                C.extend([[-y,-z,x],[-y,z,-x]])
        for h in range(4): C.append([-Y[i,1<<h],-Y[j,1<<h],x])
def verify(M,expected):
    pos=set(M)
    blue={ij for ij in pairs if B[ij] in pos}
    mask=sum(1<<j for j,ij in enumerate(pairs) if ij not in blue)
    K=sum(all(ij not in blue for ij in combinations(q,2)) for q in combinations(V,5))
    A=0
    blocked=set()
    for a,b,c,d,e,f in combinations(V,6):
        E={(a,f),(b,f),(b,e),(c,e),(c,d)}
        red=E-blue
        A+=not red
        if len(red)==1: blocked.update(red)
    can=set(pairs)-blue-blocked
    assert {ij for ij in pairs if fillable[ij] in pos}==can
    assert mask.bit_count()==expected and K==A==0
    print('VERIFIED',expected,hex(mask),'K5/AP6',K,A,'fillable',sorted(can),flush=True)
    if can:
        z=min(can)
        print('also verified 210 mask',hex(mask ^ (1<<pairs.index(z))),flush=True)
    raise SystemExit

# A replayable, template-independent UP certificate. For a branch reported
# as requiring augmentation, the extra unit is sat: all red edges blocked.
# Distinguish that conclusion from an unconditional UNSAT.
start=monotonic()
rows={}
with Glucose4(bootstrap_with=C[:relax_end]) as sol:
    count=Counter()
    for ko in out:
        a=[m211]+hole(out,ko)
        if not sol.propagate(assumptions=a)[0]:
            count['impossible outer']+=1
            continue
        if not sol.propagate(assumptions=a+[sat])[0]:
            count['augmentable outer']+=1
            print('augmentable if feasible, outer',ko,flush=True)
            continue
        surv=[]
        forced=[]
        for ki in inn:
            h=a+hole(inn,ki)
            if not sol.propagate(assumptions=h)[0]:
                count['impossible pair']+=1
            elif not sol.propagate(assumptions=h+[sat])[0]:
                forced.append(ki)
                count['augmentable pair']+=1
            else:
                surv.append(ki)
        rows[ko]=surv
        if forced:
            print('augmentable if feasible, outer',ko,'inner',forced,flush=True)
    count['saturated candidate pairs']=sum(map(len,rows.values()))
    print('UP summary',dict(count),flush=True)

# Find explicit relaxation witnesses: this distinguishes "hole branching
# fails to propagate" from "the hole pair really is compatible with every
# AP constraint, saturation, and the degree budget". Never treat these as
# Ramsey colourings. Prefer trying one representative of each round pair.
with Glucose4(bootstrap_with=C[:relax_end]) as sol:
    found=set()
    for ko,ls in sorted(rows.items(),key=lambda z:(len(z[1]),z[0])):
        for ki in ls:
            typ=(ko[0],ki[0])
            if typ in found: continue
            sol.conf_budget(1800)
            a=[m211,sat]+hole(out,ko)+hole(inn,ki)
            if sol.solve_limited(assumptions=a):
                M=set(sol.get_model())
                R={ij for ij in pairs if B[ij] not in M}
                mask=sum(1<<i for i,ij in enumerate(pairs) if ij in R)
                blocked=set(); ap=0
                for a,b,c,d,e,f in combinations(V,6):
                    rem=R.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
                    ap+=not rem
                    if len(rem)==1: blocked.update(rem)
                assert len(R)==211 and not ap and blocked==R
                nk=sum(all(ij in R for ij in combinations(q,2)) for q in combinations(V,5))
                print('saturated relaxation witness',ko,ki,hex(mask),'red K5',nk,flush=True)
                if nk==0: verify(M,211)
                found.add(typ)
            if monotonic()-start>55: break
        if monotonic()-start>55: break
    print('witnessed round pairs',sorted(found),flush=True)

for t,s in ss.items():
    del C[base:]
    template(s)
    deadline=monotonic()+min(65,(278-(monotonic()-start))/(1+sum(i>t for i in ss)))
    jobs=sorted((ko for ko in rows if rows[ko]),key=lambda k:(len(rows[k]),k))
    with Glucose4(bootstrap_with=C) as sol:
        counts=Counter()
        for ko in jobs:
            a=[sat,m211]+hole(out,ko)
            if len(rows[ko])==1: a+=hole(inn,rows[ko][0])
            sol.conf_budget(6500)
            res=sol.solve_limited(assumptions=a)
            counts[str(res)]+=1
            if res is True: verify(sol.get_model(),211)
            if res is False: print('saturated branch UNSAT',t,ko,flush=True)
            if monotonic()>deadline: break
        print('template',t,'saturation split statuses',dict(counts),'elapsed',round(monotonic()-start,1),flush=True)
```
