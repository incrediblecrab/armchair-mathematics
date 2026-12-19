```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# The seed has 90 blue edges but one AP6. Each four-peel schedule
# leaves one surviving edge and has one vacant slot. In a 210-edge
# avoider that slot MUST acquire an owner. Branch on its owner, allowing
# every root position, every outsider mask, and arbitrary other changes
# up to the stated exchange radius. A completed exclusion applies to all
# eight templates at once, not just repairs of an unaltered seed K4.
start=monotonic()
V=range(1,26)
pairs=list(combinations(V,2))
idx={z:i for i,z in enumerate(pairs)}
seed=(0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0c<<24)|0xffddc0
blue0={ij for k,ij in enumerate(pairs) if not(seed>>k&1)}
assert len(blue0)==90
P=IDPool()
F=P.id()
C=[[-F]]
B={ij:P.id() for ij in pairs}
cache={}
def OR(*xs):
    xs=tuple(sorted(set(x for x in xs if x!=F)))
    if not xs:return F
    if -F in xs:return -F
    if len(xs)==1:return xs[0]
    if xs not in cache:
        z=P.id()
        C.append([-z,*xs]);C.extend([[z,-x] for x in xs])
        cache[xs]=z
    return cache[xs]
def AND(*xs):return -OR(*(-x for x in xs))
def am(xs,k):
    if len(xs)>k:C.extend(CardEnc.atmost(xs,bound=k,vpool=P).clauses)
def sweep(A,col,rev):
    H={}
    for v in V:
        seq=[(i,v) for i in range(1,v)] if col else [(v,j) for j in range(v+1,26)]
        z=F
        for ij in reversed(seq) if rev else seq:
            H[ij],z=z,OR(z,A[ij])
    return H
L=sweep(B,True,False);R=sweep(B,False,False)
U=sweep({ij:AND(x,L[ij]) for ij,x in B.items()},False,True)
S=sweep({ij:AND(x,R[ij]) for ij,x in B.items()},True,True)
for ij,x in B.items():C.append([-x,-U[ij],-S[ij]])

vacancies={}
schedules={}
def build(A,seed_live,w='',oldholes=()):
    if len(w)==4:
        C.extend([[-x] for x in A.values()])
        assert len(seed_live)==len(oldholes)==1,(w,seed_live,oldholes)
        schedules[w]=oldholes[0]
        return
    for ch in 'OI':
        word=w+ch
        odd=w.count(ch)%2==0
        col=odd if ch=='O' else not odd
        groups={}
        for ij in A:groups.setdefault(ij[int(col)],[]).append(ij)
        D={};live=set();holes=list(oldholes)
        assert len(groups)==24-len(w)
        for v,ls in sorted(groups.items()):
            line=sorted(ls,reverse=not odd)
            z=F;hit=False
            hole=not any(ij in seed_live for ij in line)
            if hole:
                key=(word,v);holes.append(key)
                choices=vacancies[key]={}
            for k,ij in enumerate(line):
                if hole:choices[ij]=AND(A[ij],-z)
                if k:D[ij]=AND(z,A[ij])
                z=OR(z,A[ij])
                if ij in seed_live:
                    if hit:live.add(ij)
                    hit=True
            C.append([z])
        build(D,live,word,tuple(holes))
build(B,blue0)
print('seed vacancy by schedule:',schedules,flush=True)

# Exact exchange radius: with both boards having 90 blue edges, removing
# d old blue edges entails adding d new ones. The redundant reverse
# threshold greatly improves propagation. Thresholds have both directions.
def thresholds(xs,cap):
    prev=[-F]+[F]*cap
    for x in xs:
        prev=[-F]+[OR(prev[k],AND(x,prev[k-1])) for k in range(1,cap+1)]
    return prev
old=thresholds([-B[ij] for ij in pairs if ij in blue0],19)
new=thresholds([B[ij] for ij in pairs if ij not in blue0],19)
for x,y in zip(old[1:],new[1:]):C.extend([[-x,y],[x,-y]])

ds=[]
for v in V:
    extra=[P.id() for _ in range(5)]
    xs=[B[ij] for ij in pairs if v in ij]+[-d for d in extra]
    am(xs,12);am([-x for x in xs],len(xs)-12)
    C.extend([[-b,a] for a,b in zip(extra,extra[1:])])
    ds.extend(extra)
am(ds,5)
five=list(combinations(V,5))
C.extend([[B[ij] for ij in combinations(q,2)] for q in five])
phases=[(x if ij in blue0 else -x) for ij,x in B.items()]
def audit(model):
    pos=set(model)
    G={ij for ij,x in B.items() if x in pos}
    mask=sum(1<<j for j,ij in enumerate(pairs) if ij not in G)
    K=sum(not G.intersection(combinations(q,2)) for q in five)
    A=sum(all(ij in G for ij in ((a,f),(b,f),(b,e),(c,e),(c,d)))
          for a,b,c,d,e,f in combinations(V,6))
    deg=Counter(sum(v in ij for ij in pairs if ij not in G) for v in V)
    print('MODEL',hex(mask),'red edges',mask.bit_count(),'red degree frequencies',dict(deg),
          'red K5',K,'blue AP6',A,'exchange distance',len(blue0-G),flush=True)
    assert mask.bit_count()==210 and max(deg)==17 and K==A==0
    raise SystemExit

with Glucose4(bootstrap_with=C) as ck:
    keys=sorted(vacancies,key=lambda k:(len(vacancies[k]),k))
    useful=[]
    for key in keys:
        choices=[(ij,x) for ij,x in vacancies[key].items() if ck.propagate(assumptions=[x])[0]]
        print('vacancy',key,'UP-consistent owners',[ij for ij,x in choices],flush=True)
        if len(choices)>1:useful.append((len(choices),key,choices))
    assert useful
    _,key,choices=min(useful)
    # If two distinct schedules have different seed holes, cross the first
    # pair of genuinely different partitions; otherwise use one partition.
    cubes=[((ij,),[x]) for ij,x in choices]
    labels=[key]
    for _,kk,yy in sorted(useful):
        if kk==key:continue
        cross=[(a+(ij,),h+[x]) for a,h in cubes for ij,x in yy if ck.propagate(assumptions=h+[x])[0]]
        if len(cubes)<len(cross)<=100:
            cubes=cross;labels.append(kk);break
print('branch slots',labels,'UP-consistent owner cubes',len(cubes),'vars,clauses',P.top,len(C),flush=True)

for d in (3,5,7,9,11,13,16,18):
    if monotonic()-start>242:break
    since=monotonic()
    form=C+[[-old[d+1]],[-new[d+1]]]
    with Glucose4(bootstrap_with=form,with_proof=True) as sol, Glucose4(bootstrap_with=form) as ck:
        sol.set_phases(phases)
        left=[(k,h) for k,h in cubes if ck.propagate(assumptions=h)[0]]
        initial=len(left)
        for budget in (800,5500,35000):
            for k,h in left:
                if not sol.propagate(assumptions=h)[0]:continue
                sol.conf_budget(budget)
                if sol.solve_limited(assumptions=h):audit(sol.get_model())
                if monotonic()-since>23:break
            if monotonic()-since>23:break
        raw=sol.get_proof() or []
        digest=sha256();cnt=0
        for line in raw:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:continue
            ck.add_clause(c);cnt+=1
            digest.update((' '.join(map(str,c))+' 0\n').encode())
            if cnt%800==0:
                left=[(k,h) for k,h in left if ck.propagate(assumptions=h)[0]]
                if not left or monotonic()-since>32:break
        unclosed=[k for k,h in left if ck.propagate(assumptions=h)[0]]
        print('210 all templates radius',d,'initial UP open',initial,
              'global RUP additions',cnt,'sha256',digest.hexdigest(),'remaining owner cubes',
              unclosed,'sec',round(monotonic()-since,1),flush=True)
    if unclosed:break
print('elapsed',round(monotonic()-start,1),flush=True)
```
