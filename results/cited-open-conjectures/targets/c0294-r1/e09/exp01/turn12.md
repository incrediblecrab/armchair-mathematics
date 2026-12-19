```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Link the two-cycle certificates to the requested rooted path encoding.
# Normalize the root's position by rotating its factor cycle, but do NOT
# anchor a crossing hole: that would spend the same rotational symmetry twice.
def check(q, root):
    V = tuple(range(15))
    A, B = V[:q], V[q:]
    nxt = {u:C[(i+1)%len(C)] for C in (A,B) for i,u in enumerate(C)}
    pred = next(u for u in V if nxt[u]==root)
    pool = IDPool()
    arc = {(u,v):pool.id() for u in V for v in V if u!=v}
    hole = {}
    F = []
    for u,v in combinations(V,2):
        h = hole[u,v] = hole[v,u] = pool.id()
        a,b = arc[u,v],arc[v,u]
        F.extend(([a,b,h],[-a,-b],[-a,-h],[-b,-h]))
    for u in V:
        F.extend(CardEnc.equals([hole[u,v] for v in V if u!=v],2,vpool=pool,
                                encoding=EncType.seqcounter).clauses)
        F.append([arc[u,nxt[u]]])
    for u,v,w in combinations(V,3):
        a,b,c = hole[u,v],hole[v,w],hole[w,u]
        F.extend(([-a,-b,c],[-b,-c,a],[-c,-a,b]))
    # Each hole-equivalence class now has exactly three vertices.
    F.extend(CardEnc.equals([arc[u,root] for u in V if u!=root],2,vpool=pool,
                            encoding=EncType.seqcounter).clauses)
    same = pool.id()
    for u in V:
        if u not in (root,pred):
            a,h = arc[u,root],hole[u,pred]
            F.extend(([-a,-same,h],[-a,same,-h]))

    # R(mask,i) is forced when the root reaches i via exactly mask.
    U = tuple(u for u in V if u!=root)
    full = (1<<14)-1
    base = pool.top+1
    bit = [1<<i for i in range(14)]
    with Minisat22(bootstrap_with=F) as db:
        add = db.add_clause
        for i,u in enumerate(U):
            add([-arc[root,u],base+14*bit[i]+i])
            add([-(base+14*full+i),-arc[u,root]])
        for i,u in enumerate(U):
            for j,v in enumerate(U):
                if i==j:
                    continue
                rem = full^bit[i]^bit[j]
                s = rem
                a = -arc[u,v]
                delta = 14*bit[j]+j-i
                while True:
                    z = base+14*(s|bit[i])+i
                    add([-z,a,z+delta])
                    if not s:
                        break
                    s = (s-1)&rem
        for mode in (same,-same):
            assert db.propagate(assumptions=[mode])[0]

        digest = sha256()
        checked = 0
        def verify(steps):
            nonlocal checked
            assumptions = [arc[u,v] for u,v in steps]
            for mode in (same,-same):
                assert not db.propagate(assumptions=[mode]+assumptions)[0], (q,root,steps,mode)
            # Also check without either root-type assumption: the merge
            # clause itself, not just both guarded variants, is RUP.
            assert not db.propagate(assumptions=assumptions)[0]
            digest.update((repr(steps)+"\n").encode())
            checked += 1
        for u in A:
            for v in B:
                verify(((u,nxt[v]),(v,nxt[u])))
        for i,k in combinations(A,2):
            for j,l in combinations(B,2):
                for s,t in ((j,l),(l,j)):
                    verify(((i,nxt[s]),(k,nxt[t]),(t,nxt[i]),(s,nxt[k])))
    return checked,digest.hexdigest()[:16]

start = monotonic()
for q in range(3,8):
    for root in (0,q):
        n,h = check(q,root)
        print("factor lengths",(q,15-q),"root on",q if root==0 else 15-q,
              "rooted path RUP reconnections",n,"each checked same/different/unrestricted",
              "hash",h,"elapsed",round(monotonic()-start,2),flush=True)
```
