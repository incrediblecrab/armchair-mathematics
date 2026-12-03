```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np

# Unrestricted subcase common to all 19 roots: an exceptional S whose
# five-point complement has at most six distinct traces. No assumption
# about missing traces on Q, symmetry, or ranks of the nine-point members.
# In particular this covers VC dimension <=1 on the complement, by Sauer.
w = (252,224,189,144,84)
lo = (252,224,189,144,42)
chains = []
for pi in permutations(range(4)):
    c = [0]
    for j in pi:
        c.append(c[-1] | (1<<j))
    chains.append(tuple(c))
acs = [()]
for x in range(16):
    acs += [a+(x,) for a in acs if all((x&y) not in (x,y) for y in a)]
assert len(acs)==168

# Along any maximal chain of 2^S, the total number of occurrences of its
# five traces is <=6: each outside trace indexes an antichain on S.
# Every core trace occurs, since S is shattered. Thus any surplus trace
# occurs exactly twice, and the set of surplus traces is an antichain.
# The previously certified size cutoff is 21, so at least five surplus
# traces are needed. Check their possibilities without a rank assumption.
surplus = [a for a in acs if len(a)>=5]
print("possible surplus sets by (size, sorted ranks):",
      Counter((len(a),tuple(x.bit_count() for x in a)) for a in surplus),flush=True)
assert all(all(x.bit_count()==2 for x in a) for a in surplus)
D6 = tuple(x for x in range(16) if x.bit_count()==2)
assert {frozenset(a) for a in surplus} == {frozenset(D6)} | {
    frozenset(set(D6)-{x}) for x in D6}

def direct(B):
    bs=set(B)
    assert len(bs)==len(B) and not any(x!=y and x&y==x for x in B for y in B)
    sh=[s for s in range(512) if len({s&x for x in B})==1<<s.bit_count()]
    assert 15 in sh and 15 not in bs and 496 not in bs
    h=[sum(s.bit_count()==k for s in sh) for k in range(5)]
    t=sum(s.bit_count()==4 and s not in bs and (511^s) not in bs for s in sh)
    return sum(a*b for a,b in zip(w,h))-252*len(B)-42*t,h,t

# Enumerate the possible six core fibers, UNLABELED for now. A chain
# through a surplus trace has six occurrences, so every fiber must meet it.
def fiber_lists(D):
    saturated=[c for c in chains if set(c)&set(D)]
    types=[a for a in acs if all(any(x in a for x in c) for c in saturated)]
    for X in combinations_with_replacement(types,6):
        if all(sum(x in a for a in X)==1+(x in D) for x in range(16)):
            yield X

tail=np.array(list(combinations_with_replacement(range(64),3)),dtype=np.int16)
powers=np.array([1,2,4,8,16],dtype=np.int16)
def run(X):
    size=sum(map(len,X))
    # An outside coordinate is one column of six bits. Enumerate five
    # columns in nondecreasing order, quotienting only their permutations.
    # Whenever x <= z for core members in different fibers i,j, some
    # column must take values (1,0) on i,j. Impose label distinctness
    # explicitly as well as incomparability and exceptional endpoints.
    i0=next(i for i,a in enumerate(X) if 0 in a)
    i4=next(i for i,a in enumerate(X) if 15 in a)
    tests=[((lambda c,i=i,j=j: (c>>i&1) and not(c>>j&1)))
           for i,a in enumerate(X) for j,b in enumerate(X)
           if i!=j and any((x&z)==x for x in a for z in b)]
    tests += [(lambda c,i=i,j=j: ((c>>i)^(c>>j))&1) for i,j in combinations(range(6),2)]
    tests += [lambda c:not(c>>i0&1),lambda c:bool(c>>i4&1)]
    assert len(tests)<=63
    cover=np.array([sum(int(bool(f(c)))<<j for j,f in enumerate(tests))
                    for c in range(64)],dtype=np.uint64)
    need=np.uint64((1<<len(tests))-1)
    tc=cover[tail[:,0]]|cover[tail[:,1]]|cover[tail[:,2]]

    # For any group of fibers, precompute the exact 16-bit set of core
    # probes it shatters. Fixing 0, 1, or 2 outside probe coordinates
    # amounts to intersecting the appropriate sets of shattered probes.
    # Three outside coordinates cannot be shattered using six labels.
    sh=[]
    for g in range(64):
        v={x for i,a in enumerate(X) if g>>i&1 for x in a}
        sh.append(sum(1<<s for s in range(16)
                      if len({s&x for x in v})==1<<s.bit_count()))
    def price(v,d):
        return sum(lo[d+s.bit_count()] for s in range(16)
                   if s.bit_count()+d<=4 and v>>s&1)
    h1=np.array([sh[c]&sh[63^c] for c in range(64)],dtype=np.int64)
    h2=np.array([[sh[c&d]&sh[c&(63^d)]&sh[(63^c)&d]&sh[63^(c|d)]
                  for d in range(64)] for c in range(64)],dtype=np.int64)
    p1=np.array([price(int(v),1) for v in h1],dtype=np.int64)
    p2=np.array([[price(int(v),2) for v in row] for row in h2],dtype=np.int64)
    base=price(sh[63],0)-252*size
    best=10**9
    pessimistic=10**9
    cnt=0
    bestB=None
    for b in range(64):
        z=int(np.searchsorted(tail[:,0],b))
        t=tail[z:]
        for a in range(b+1):
            good=t[(tc[z:]|cover[a]|cover[b])==need]
            if not len(good): continue
            cnt+=len(good)
            C=np.column_stack((np.full(len(good),a,dtype=np.int16),
                               np.full(len(good),b,dtype=np.int16),good))
            V=base+p1[C].sum(axis=1)
            for i,j in combinations(range(5),2):
                V+=p2[C[:,i],C[:,j]]
            pessimistic=min(pessimistic,int(V.min()))
            ix=np.flatnonzero(V<best)
            if not len(ix): continue
            C=C[ix]; V=V[ix].copy()
            labels=[((C>>i)&1)@powers for i in range(6)]
            # Refund 42 exactly for each shattered, represented four-set.
            # S itself is exceptional, so only 1- and 2-outside probes
            # can produce such refunds.
            for d in (1,2):
                for js in combinations(range(5),d):
                    zprobe=sum(1<<j for j in js)
                    hh=(h1[C[:,js[0]]] if d==1 else h2[C[:,js[0]],C[:,js[1]]])
                    for s in range(16):
                        if s.bit_count()+d!=4: continue
                        rep=np.zeros(len(C),dtype=bool)
                        for i,v in enumerate(X):
                            if s in v: rep|=(labels[i]==zprobe)
                            if (15^s) in v: rep|=(labels[i]==(31^zprobe))
                        V+=42*(rep & ((hh>>s&1)!=0))
            j=int(V.argmin())
            if int(V[j])<best:
                best=int(V[j])
                bestB=sorted((int(labels[i][j])<<4)|x for i,v in enumerate(X) for x in v)
                val,h,t4=direct(bestB)
                assert val==best
                if val<0:
                    print("CREDIT COUNTEREXAMPLE:",bestB,size,h,t4,val,flush=True)
                    raise SystemExit
    assert bestB is not None
    val,h,t4=direct(bestB)
    print("size,core fibers,legal outside-column multisets:",size,X,cnt,
          "\nminimum before representation refund, exact minimum:",pessimistic,best,
          "\ndirect minimizer: masks,h,t:",bestB,h,t4,flush=True)

for D in (tuple(x for x in D6 if x!=3),D6):
    templates=list(fiber_lists(D))
    print("surplus size,complete core-fiber templates:",len(D),len(templates),flush=True)
    for X in templates:
        run(X)
```
