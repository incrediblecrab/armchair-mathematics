```python
from pathlib import Path
import sys
work=Path("/tmp/ref405_j09g0_l2")
sys.path.insert(0,str(work))
from engine import *
import json, random
from collections import Counter

extra=r'''
from engine import *
from itertools import product

def strengthen(f):
    add=f.sol.add_clause
    for root in (f.u,f.v):
        seq=[(root+i)%40 for i in range(1,40)]
        # In a blue neighborhood, every nonincreasing subsequence of levels
        # is a red clique, even if it straddles the original linear cut.
        # Recover level variables from their allocation, not from a SAT model.
        # Instead allocate levels anew and also express their order by thresholds.
        p=f.p
        levels={w:[p.id() for _ in range(3)] for w in seq}
        for w,L in levels.items():
            edge=e(w,root)
            add([-edge,*L])
            for z in L: add([-z,edge])
            for i,j in combinations(L,2): add([-i,-j])
        other=f.v if root==f.u else f.u
        add([levels[other][1]])
        for side,r in ((f.A,0 if root==f.u else 2),(f.B,2 if root==f.u else 0)):
            for x in side: add([-f.q[x],levels[x][r]])
        for x,y in combinations(seq,2):
            for r in range(3):
                for k in range(r+1):
                    add([-levels[x][r],-levels[y][k],-e(x,y)])
        old={}
        for i,w in enumerate(seq):
            cur={(r,h):p.id() for r in range(3) for h in range(1,min(9,i+1)+1)}
            for (r,h),z in cur.items():
                if (r,h) in old: add([-old[r,h],z])
                if r<2: add([-cur[r+1,h],z])
                if h==1: add([-levels[w][r],z])
                elif (r,h-1) in old: add([-levels[w][r],-old[r,h-1],z])
            for r in range(3):
                if (r,9) in old: add([-levels[w][r],-old[r,9]])
            old=cur
    # The gap implication holds for all actual K4s, not just selected ones.
    for x in f.A:
        for y in f.B:
            g=[-f.q[x],-f.q[y],-e(x,y)]
            K=sorted((f.u,f.v,x,y))
            for i,h in enumerate(K):
                j=K[(i+1)%4]
                for k in range(1,(j-h)%40):
                    w=(h+k)%40
                    add(g+[-e(h,w),-e(w,j)])

def small_red(f,S):
    S=frozenset(S)
    rest=sorted(set(V)-S)
    guard=[f.q[x] for x in f.A if x not in S]
    # Two outsiders and eight common clique vertices: directly test both
    # paper patterns. Remove subsumed clauses with the same guard.
    cls=set()
    for inside in combinations(sorted(S),8):
        for out in combinations(rest,2):
            T=sorted(inside+out)
            for pat in orders:
                c=frozenset(e(T[i],T[j]) for i,j in zip(pat,pat[1:]) if T[i] not in S or T[j] not in S)
                cls.add(c)
    kept=set()
    for c in sorted(cls,key=len):
        if not any(frozenset(a) in kept for k in range(1,len(c)) for a in combinations(c,k)):
            kept.add(c); f.sol.add_clause(guard+sorted(c))

def key(s,u,v,holes):
    return ','.join(map(str,(s,u,v,*sorted(holes))))
'''
(work/'extra.py').write_text(extra)
from extra import *
# Test all four c values together first: a parent UNSAT covers four placements.
# The historical log lacks individual IDs, so include previously excluded placements.
out=work/'group.json'
db=json.loads(out.read_text()) if out.exists() else {}
start=monotonic()
stop=False
anc=list(anchors(9))
# Interleave straight and wraparound placements; keep each solver's learned clauses.
anc=[anc[i] for i in (0,13,6,15,12,17,1,14,7,16,2,3,4,5,8,9,10,11)]
for u,v,A,B in anc:
    if monotonic()-start>258 or stop: break
    f=Full(u,v,A,B,9,solver='cadical195')
    strengthen(f)
    holes=list(combinations(A,2))
    random.Random(37).shuffle(holes)
    results=Counter()
    for h in holes:
        tag=key(9,u,v,h)
        if db.get(tag)=='U': continue
        if monotonic()-start>258: break
        S=set(A)-set(h)
        small_red(f,S)
        asm=[f.q[x] if x in S else -f.q[x] for x in A]
        r=f.run(asm,4200)
        code='U' if r is False else 'M' if r is True else '?'
        db[tag]=code
        results[code]+=1
        if r is True: stop=True;break
        if sum(results.values())%10==0:
            print("anchor",u,v,"holes",dict(results),"seconds",round(monotonic()-start,1),flush=True)
    f.sol.delete()
    out.write_text(json.dumps(db))
    print("anchor done/paused",u,v,dict(results),"total",dict(Counter(db.values())),flush=True)
print("9-of-11 full-order joint-c results",dict(Counter(db.values())),
      "local-only rejections 0; each U covers c=12,13,14,15",flush=True)
```
