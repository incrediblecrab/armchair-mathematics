```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from collections import Counter
from math import comb, factorial
from hashlib import sha256
from time import monotonic
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# At 210 the hole branch is "all occupied". Test actual root placements
# within that branch. Use the supplied one-AP near miss only to choose
# placements, never to fix any outsider-to-outsider edge colour except
# those logically forced by the template. Distance counts outsiders whose
# entire four-bit root mask changes, NOT the number of edited graph edges.
start = monotonic()
V = tuple(range(25))
pairs = list(combinations(V,2))
idx = {ab:i for i,ab in enumerate(pairs)}
seed = (0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0c << 24) | 0xffddc0
def blue0(a,b):
    return not (seed >> idx[tuple(sorted((a,b)))] & 1)
def pathcount(red):
    return sum(not any(red >> idx[ab] & 1 for ab in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(V,6))
assert seed.bit_count()==210 and pathcount(seed)==1

maps = [[sum(1<<q[i] for i in range(4) if m>>i&1) for m in range(16)]
        for q in permutations(range(4))]
heavy = [m for m in range(1,16) if m.bit_count()>1]
T = []
for sz in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
    sing=tuple(1<<i for i in range(4) for _ in range(sz[i]))
    orb=set()
    for h in combinations_with_replacement(heavy,21-len(sing)):
        if all(sum(m>>i&1 for m in h)==7-sz[i] for i in range(4)):
            orb.add(min(tuple(sorted(a[x] for x in sing+h)) for a in maps))
    T.extend(sorted(orb))
ids=(3,4,7,8,9,11,14,15)
hist=[]; owner=[]
for t in ids:
    for s in sorted({tuple(sorted(z[m] for m in T[t])) for z in maps}):
        hist.append(tuple(s.count(m) for m in range(16)))
        owner.append(t)
ht = np.array(hist,dtype=np.int16)
roots=[]; distances=[]
for q in combinations(V,4):
    if any(blue0(a,b) for a,b in combinations(q,2)): continue
    vs=tuple(a for a in V if a not in q)
    masks=tuple(sum(1<<i for i,r in enumerate(q) if blue0(r,a)) for a in vs)
    H=tuple(masks.count(m) for m in range(16))
    roots.append((q,vs,masks,H))
    distances.append(np.maximum(ht-np.array(H,dtype=np.int16),0).sum(axis=1))
dist=np.array(distances)
print('unaltered seed red K4 roots',len(roots),'distinct oriented target histograms',len(ht),flush=True)

# Exact path obstruction and all full peeling schedules, independent of seed.
P=IDPool()
F=P.id()
C=[[-F]]
B={ab:P.id() for ab in pairs}
cache={}
def OR(*xs):
    xs=tuple(sorted(set(x for x in xs if x!=F)))
    if not xs:return F
    if -F in xs:return -F
    if len(xs)==1:return xs[0]
    if xs not in cache:
        z=P.id()
        C.append([-z,*xs]); C.extend([[z,-x] for x in xs])
        cache[xs]=z
    return cache[xs]
def AND(*xs):return -OR(*(-x for x in xs))
def am(xs,k):
    if len(xs)>k:C.extend(CardEnc.atmost(xs,bound=k,vpool=P).clauses)
def sweep(A,col,rev):
    H={}
    for v in V:
        seq=[(i,v) for i in range(v)] if col else [(v,j) for j in range(v+1,25)]
        x=F
        for ab in reversed(seq) if rev else seq:
            H[ab],x=x,OR(x,A[ab])
    return H
L=sweep(B,True,False); R=sweep(B,False,False)
U=sweep({ab:AND(x,L[ab]) for ab,x in B.items()},False,True)
S=sweep({ab:AND(x,R[ab]) for ab,x in B.items()},True,True)
for ab,x in B.items():C.append([-x,-U[ab],-S[ab]])

def full(A,w=''):
    if len(w)==4:
        C.extend([[-x] for x in A.values()])
        return
    for ch in 'OI':
        odd=w.count(ch)%2==0
        col=odd if ch=='O' else not odd
        groups={}
        for ab in A:groups.setdefault(ab[int(col)],[]).append(ab)
        assert len(groups)==24-len(w)
        D={}
        for cells in groups.values():
            prev=F
            for j,ab in enumerate(sorted(cells,reverse=not odd)):
                if j:D[ab]=AND(A[ab],prev)
                prev=OR(prev,A[ab])
            C.append([prev])
        full(D,w+ch)
full(B)
extras=[]
for v in V:
    ds=[P.id() for _ in range(5)]
    xs=[x for ab,x in B.items() if v in ab]+[-d for d in ds]
    am(xs,12);am([-x for x in xs],len(xs)-12)
    C.extend([[-b,a] for a,b in zip(ds,ds[1:])])
    extras+=ds
am(extras,5)
C.extend([[B[ab] for ab in combinations(q,2)] for q in combinations(V,5)])

def label(q,ms):
    return ','.join(str(i+1) for i in q)+':'+''.join(format(m,'x') for m in ms)
def units(q,vs,ms):
    h=[-B[ab] for ab in combinations(q,2)]
    for v,m in zip(vs,ms):
        for i,r in enumerate(q):
            x=B[tuple(sorted((r,v)))]
            h.append(x if m>>i&1 else -x)
    for m in (1,2,4,8):
        h.extend(B[ab] for ab in combinations([v for v,x in zip(vs,ms) if x==m],2))
    return h
def audit(model,t,name):
    pos=set(model)
    red=sum(1<<i for i,ab in enumerate(pairs) if B[ab] not in pos)
    nr=sum(all(red>>idx[ab]&1 for ab in combinations(q,2)) for q in combinations(V,5))
    npth=pathcount(red)
    deg=[sum(red>>i&1 for i,ab in enumerate(pairs) if v in ab) for v in V]
    print('MODEL',t,name,hex(red),'red edges',red.bit_count(),'red K5',nr,'blue AP6',npth,
          'max red degree',max(deg),flush=True)
    assert red.bit_count()==210 and nr==npth==0 and max(deg)==17
    raise SystemExit

for t in ids:
    js=np.flatnonzero(np.array(owner)==t)
    minimum=int(dist[:,js].min())
    radius=max(2,minimum)
    locations=np.argwhere(dist[:,js]<=radius)
    entries=[]
    total=Counter()
    for ri,jj in locations:
        j=int(js[jj]);q,vs,ms,H=roots[ri]
        add=tuple(m for m in range(16) for _ in range(max(0,hist[j][m]-H[m])))
        sub=[(m,H[m]-hist[j][m]) for m in range(16) if H[m]>hist[j][m]]
        d=len(add)
        ways=factorial(d)
        for k in Counter(add).values():ways//=factorial(k)
        for m,k in sub:ways*=comb(H[m],k)
        total[d]+=ways
        entries.append((d,int(ri),j,add,sub))
    # Enumerate all minimum-mask repairs for each root/histogram pair in
    # range. Cap only the number sent to the solver, never the stated counts.
    jobs=[]
    for d,ri,j,add,sub in sorted(entries):
        q,vs,ms,H=roots[ri]
        choices=[list(combinations([i for i,x in enumerate(ms) if x==m],k)) for m,k in sub]
        for blocks in product(*choices):
            loc=tuple(i for block in blocks for i in block)
            for vals in sorted(set(permutations(add))):
                m=list(ms)
                for i,x in zip(loc,vals):m[i]=x
                name=label(q,m)
                jobs.append((name,units(q,vs,m)))
                if len(jobs)>=2500:break
            if len(jobs)>=2500:break
        if len(jobs)>=2500:break
    print('template',t,'minimum changed outsider masks',minimum,'placement counts by distance',
          dict(sorted(total.items())),'testing',len(jobs),flush=True)
    assert len({name for name,_ in jobs})==len(jobs)
    since=monotonic()
    with Glucose4(bootstrap_with=C) as ck, Glucose4(bootstrap_with=C,with_proof=True) as sol:
        pending=[(name,h) for name,h in jobs if ck.propagate(assumptions=h)[0]]
        initial=len(pending)
        sol.set_phases([(-x if seed>>idx[ab]&1 else x) for ab,x in B.items()])
        for budget in (800,6500,35000):
            for name,h in pending:
                if not sol.propagate(assumptions=h)[0]:continue
                sol.conf_budget(budget)
                if sol.solve_limited(assumptions=h):audit(sol.get_model(),t,name)
                if monotonic()-since>14:break
            if monotonic()-since>14:break
        raw=sol.get_proof() or []
        digest=sha256();cnt=0
        for line in raw:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:continue
            ck.add_clause(c)
            cnt+=1;digest.update((' '.join(map(str,c))+' 0\n').encode())
            if cnt%1500==0:
                pending=[(name,h) for name,h in pending if ck.propagate(assumptions=h)[0]]
                if not pending or monotonic()-since>27:break
        left=[name for name,h in pending if ck.propagate(assumptions=h)[0]]
        print('template',t,'initial UP exclusions',len(jobs)-initial,'additional checked exclusions',
              initial-len(left),'global RUP additions',cnt,'sha256',digest.hexdigest(),
              'unclosed',len(left),'unclosed labels' if len(left)<=12 else 'first unclosed labels',
              left[:12],flush=True)
    if monotonic()-start>267:break
print('elapsed',round(monotonic()-start,1),flush=True)
```
