```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
from hashlib import sha256
from pysat.formula import IDPool
from pysat.solvers import Solver

# Only exact height 6 remains. Use a canonical longest path: finish as
# early as possible, then choose each predecessor as late as possible.
# Deleting vertices outside this path preserves it and its canonicity.
h = 6
deadline = monotonic() + 250

@lru_cache(None)
def base(n):
    p = IDPool()
    E = {ij:p.id(("E",*ij)) for ij in combinations(range(n),2)}
    C = []
    one = p.id("true")
    C.append([one])
    def add(*ls):
        if one not in ls: C.append([x for x in ls if x != -one])
    def v(k,i,j):
        return p.id((k,i,j))
    def T(j,r):
        if r <= 1: return one
        if r > min(j+1,h): return -one
        return v("T",j,r)

    for j in range(n):
        ws = []
        for r in range(2,min(j+1,h)+1): add(-T(j,r),T(j,r-1))
        for i in range(j):
            w = v("pred",i,j)
            ws.append(w)
            add(-w,E[i,j])
            for r in range(1,min(i+1,h)+1):
                add(-E[i,j],-T(i,r),T(j,r+1))
            for r in range(3,min(j+1,h)+1):
                add(-w,-T(j,r),T(i,r-1))
        add(-T(j,2),*ws)

    for i,m,j in combinations(range(n),3):
        add(-E[i,m],-E[m,j],v("P",i,j))
        if m-i>=2 and j-m>=2:
            add(-v("P",i,m),-v("P",m,j),-E[i,j])
    for j in range(n):
        for i in range(1,j):
            add(E[i-1,j],v("L",i,j))
            if i>1: add(-v("L",i-1,j),v("L",i,j))
        for i in range(j-1):
            add(E[i,j-1],v("D",i,j))
            if j>i+2: add(-v("D",i,j-1),v("D",i,j))
    for b in range(1,n):
        for e in range(b+3,n-1):
            o,u=v("O",b,e),v("I",b,e)
            add(-v("L",b,e+1),E[b,e+1],o)
            if e+1<n-1: add(-v("O",b,e+1),o)
            add(-v("D",b+1,e),E[b+1,e],u)
            if b+1<=e-3: add(-v("I",b+1,e),u)
            add(-o,-u,E[b,e])

    for a in range(n):
        for b,c,d,e in combinations(range(a+1,min(n,a+10)),4):
            add(-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[a,e])
        for b,c,d,e,f in combinations(range(a+1,min(n,a+10)),5):
            add(E[a,f],E[b,f],E[b,e],E[c,e],E[c,d])
    return C,E,p,one,T

def instance(blocks):
    # Each (a,b,t) contributes exactly t extras in gaps a,...,b.
    # Blocks are disjoint; gaps not in a block are empty.
    n=h+sum(t for a,b,t in blocks)
    B,E,p,one,T=base(n)
    C=B.copy()
    def add(*ls):
        if one not in ls: C.append([x for x in ls if x != -one])
    S=[]
    for r in range(h):
        lo=r+sum(t for a,b,t in blocks if b<=r)
        hi=r+sum(t for a,b,t in blocks if a<=r)
        row={j:p.id(("mark",r,j)) for j in range(lo,hi+1)}
        S.append(row)
        add(*row.values())
        for s,z in combinations(row.values(),2): add(-s,-z)
        for j,s in row.items():
            add(-s,T(j,r+1))
            add(-s,-T(j,r+2))
            if r==h-1:
                for x in range(j): add(-s,-T(x,h))
    for r in range(h-1):
        for i,s in S[r].items():
            add(-s,*(z for j,z in S[r+1].items() if j>i))
            for j,z in S[r+1].items():
                if i>=j:
                    add(-s,-z)
                else:
                    add(-s,-z,E[i,j])
                    for x in range(i+1,j):
                        add(-s,-z,-E[x,j],-T(x,r+1))
    for r in range(h-4):
        for i,s in S[r].items():
            for j,z in S[r+4].items():
                if j>=i+4: add(-s,-z,-E[i,j])
    return C,E,S

def rup(C,proof):
    steps=0
    with Solver(name="m22",bootstrap_with=C) as ck:
        for line in proof:
            if line.startswith("d"): continue
            ls=list(map(int,line.split()))
            assert ls and ls[-1]==0
            c=ls[:-1]
            assert not ck.propagate(assumptions=[-x for x in c])[0]
            steps+=1
            if not c: return steps
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return steps

def certificate(n,mask):
    R={e for k,e in enumerate(combinations(range(n),2)) if mask>>k&1}
    red=sum((a,b) in R and (b,c) in R and (c,d) in R and (d,e) in R and (a,e) in R
            for a,b,c,d,e in combinations(range(n),5))
    blue=sum((a,f) not in R and (b,f) not in R and (b,e) not in R and
             (c,e) not in R and (c,d) not in R for a,b,c,d,e,f in combinations(range(n),6))
    ranks=[]
    for j in range(n):
        ranks.append(1+max((ranks[i] for i in range(j) if (i,j) in R),default=0))
    path=[ranks.index(max(ranks))]
    while ranks[path[-1]]>1:
        j=path[-1]
        path.append(max(i for i in range(j) if (i,j) in R and ranks[i]==ranks[j]-1))
    return red,blue,tuple(reversed(path))

largest=0
checked=0
total_steps=0
unknowns=0
digest=sha256()
def test(blocks,budget):
    global largest,checked,total_steps,unknowns
    n=h+sum(t for a,b,t in blocks)
    C,E,S=instance(blocks)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is None:
            unknowns+=1
        elif ans:
            pos=set(s.get_model())
            mask=sum(1<<i for i,x in enumerate(E.values()) if x in pos)
            red,blue,path=certificate(n,mask)
            marked=tuple(next(j for j,x in row.items() if x in pos) for row in S)
            assert red==blue==0 and len(path)==h and path==marked
            if n>largest:
                largest=n
                print("SAT",n,hex(mask),"canonical path (0-based)",path,
                      f"MC5 {red}/{comb(n,5)} AP6 {blue}/{comb(n,6)}",flush=True)
        else:
            proof=s.get_proof() or []
            steps=rup(C,proof)
            checked+=1
            total_steps+=steps
            digest.update(repr(blocks).encode()+b"\n"+("\n".join(proof)+"\n").encode())
            print("RUP blocker",blocks,"steps",steps,flush=True)
        return ans

G=h+1
Q=23-h
# Represent every 23-vertex path-position choice, without prescribing
# either the colours of non-path edges or ranks of other vertices.
def gaps(path):
    z=(-1,)+path+(23,)
    return tuple(b-a-1 for a,b in zip(z,z[1:]))
targets={gaps(path) for path in combinations(range(23),h)}
assert len(targets)==comb(23,h)
intervals=[(a,b) for a in range(G) for b in range(a,G) if b-a+1<G]
lo={i:0 for i in intervals}
hi={i:Q+1 for i in intervals}
history={}
# Compute reusable interval caps. Prefer cheap smaller projections and
# record UNKNOWN separately from either endpoint of the certified range.
phase=monotonic()+80
for passno in range(5):
    for a,b in sorted(intervals,key=lambda i:(i[1]-i[0],i)):
        if monotonic()>=phase or largest==23: break
        w=b-a+1
        if passno==0: t=min(Q,3*w+1)
        elif hi[a,b]==Q+1: t=min(Q,max(lo[a,b]+1,3*w+1+passno))
        else: t=(lo[a,b]+hi[a,b])//2
        if t<=lo[a,b] or t>=hi[a,b] or (a,b,t) in history: continue
        ans=test(((a,b,t),),2500 if passno<2 else 6000)
        history[a,b,t]=ans
        if ans is True: lo[a,b]=t
        if ans is False: hi[a,b]=t
    if monotonic()>=phase or largest==23: break
for (a,b),t in hi.items():
    if t<=Q: targets={g for g in targets if sum(g[a:b+1])<t}
print("canonical interval caps",[(a,b,t-1) for (a,b),t in hi.items() if t<=Q],
      "surviving exact positions",len(targets),flush=True)

# Choose the four-group partition with the fewest surviving profiles,
# subject to at most two gaps per group; retain its identity in output.
parts=[]
for cuts in combinations(range(1,G),3):
    ends=(0,)+cuts+(G,)
    groups=tuple((a,b-1) for a,b in zip(ends,ends[1:]))
    if max(b-a+1 for a,b in groups)>2: continue
    profiles={tuple(sum(g[a:b+1]) for a,b in groups) for g in targets}
    parts.append((len(profiles),groups,profiles))
_,groups,rem=min(parts,key=lambda x:(x[0],x[1]))
initial=len(rem)
print("groups",groups,"initial surviving profiles",initial,flush=True)

# Multiplicity-based scoring selects a small induced obstruction common
# to many surviving profiles. Every UNSAT deletion certificate covers
# the whole coordinatewise upper cone; SAT certifies its lower cone.
def below(x,y): return all(a<=b for a,b in zip(x,y))
def compositions(t,d):
    if d==1:
        yield (t,)
    else:
        for i in range(t+1):
            for tail in compositions(t-i,d-1): yield (i,)+tail
cover={}
for t in range(Q-6,Q+1):
    for q in compositions(t,4):
        hit={z for z in rem if below(q,z)}
        if hit: cover[q]=hit
tries={}
blockers=[]
sat=[]
while rem and largest<23 and monotonic()<deadline:
    options=[]
    for q,cs in cover.items():
        tries_q=tries.get(q,0)
        if tries_q>=2: continue
        hits=len(cs & rem)
        if hits:
            score=hits*1.53**(sum(q)-(Q-6))/(1+18*tries_q)
            options.append((score,sum(q),q))
    if not options: break
    _,_,q=max(options)
    blocks=tuple((a,b,x) for (a,b),x in zip(groups,q))
    ans=test(blocks,3000 if q not in tries else 18000)
    if ans is None:
        tries[q]=tries.get(q,0)+1
    elif ans:
        sat.append(q)
        cover={x:cs for x,cs in cover.items() if not below(x,q)}
    else:
        blockers.append(q)
        rem.difference_update(cover[q])
        del cover[q]
        if len(blockers)%10==0 or not rem:
            print("group blockers",len(blockers),"remaining profiles",len(rem),flush=True)

print("height 6: grouped blockers",blockers,flush=True)
if len(rem)<=120: print("remaining grouped profiles",sorted(rem),flush=True)
print("remaining",len(rem),"of",initial,"RUP checks",checked,"RUP additions",total_steps,
      "sha256",digest.hexdigest(),"unknown queries",unknowns,"largest SAT",largest,flush=True)
```
