```python
from itertools import combinations, combinations_with_replacement
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Compose the two-cycle proof with rooted reachability, separately for both
# in-neighbor types. No crossing-hole anchor: the root can be normalized
# on its factor cycle without using the same symmetry a second time.
W = (0,1,4,11)
X = [tuple(sorted((4,)+t)) for t in combinations_with_replacement(range(-3,3),14)
     if sum(t)==-4 and sum(W[abs(x)] for x in t)<=14]
assert len(X)==24
start = monotonic()

def cap(F, pool, xs, n):
    if n < len(xs):
        F.extend(CardEnc.atmost(xs,n,vpool=pool,encoding=EncType.seqcounter).clauses)

def pair(q):
    p = 15-q
    V = tuple(range(15))
    A,B = V[:q],V[q:]
    nxt = {u:C[(i+1)%len(C)] for C in (A,B) for i,u in enumerate(C)}
    pool,F = IDPool(),[]
    e,h = {},{}
    for u in A:
        for v in B:
            x,y,z = pool.id(),pool.id(),pool.id()
            e[u,v],e[v,u] = x,y
            h[u,v] = h[v,u] = z
            F.extend(([x,y,z],[-x,-y],[-x,-z],[-y,-z]))
    for C,D in ((A,B),(B,A)):
        for u in C:
            cap(F,pool,[h[u,v] for v in D],2)
            for v in D:
                F.append([-h[u,v],-h[u,nxt[v]]])
    for i,k in combinations(A,2):
        for j,l in combinations(B,2):
            for zs in combinations((h[i,j],h[i,l],h[k,j],h[k,l]),3):
                F.append([-z for z in zs])
    m = min(2*q,10)
    score2 = 2*max(max(sum(x[-q:]),-sum(x[:q])) for x in X)
    low = (q*p-m-score2+1)//2
    cap(F,pool,[h[u,v] for u in A for v in B],m)
    for rev in (False,True):
        rows = [[e[v,u] if rev else e[u,v] for v in B] for u in A]
        cap(F,pool,[-s for row in rows for s in row],q*p-low)
        for row in rows:
            cap(F,pool,row,9)
    merges = [((u,nxt[v]),(v,nxt[u])) for u in A for v in B]
    for i,k in combinations(A,2):
        for j,l in combinations(B,2):
            for s,t in ((j,l),(l,j)):
                merges.append(((i,nxt[s]),(k,nxt[t]),(t,nxt[i]),(s,nxt[k])))
    lemmas = [[-e[uv] for uv in cuts] for cuts in merges]

    with Glucose4(bootstrap_with=F+lemmas,with_proof=True) as sat:
        timer = Timer(28,sat.interrupt)
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if ans is not False:
            print((q,p),"unanchored pair solve:",ans,flush=True)
            return
        proof = [list(map(int,s.split()))[:-1] for s in sat.get_proof() if not s.startswith("d")]
    for u,v in combinations(V,2):
        if (u,v) not in h:
            x,y,z = pool.id(),pool.id(),pool.id()
            e[u,v],e[v,u] = x,y
            h[u,v]=h[v,u]=z
            F.extend(([x,y,z],[-x,-y],[-x,-z],[-y,-z]))
    for u in V:
        F.append([e[u,nxt[u]]])
        F.extend(CardEnc.equals([h[u,v] for v in V if u!=v],2,vpool=pool,
                                encoding=EncType.seqcounter).clauses)
    for u,v,w in combinations(V,3):
        a,b,c = h[u,v],h[v,w],h[w,u]
        F.extend(([-a,-b,c],[-b,-c,a],[-c,-a,b]))

    for root in (A[0],B[0]):
        pred = next(u for u in V if nxt[u]==root)
        R = CardEnc.equals([e[u,root] for u in V if u!=root],2,vpool=pool,
                           encoding=EncType.seqcounter).clauses
        # These are literal clauses from the full subset-path CNF; keep
        # only those invoked by some proof of a reconnection lemma.
        states,dp = {},set()
        for cuts in merges:
            succ = dict(nxt)
            succ.update(cuts)
            mask,u,prev = 0,root,None
            for _ in range(14):
                v = succ[u]
                assert v!=root and not (mask>>v&1)
                mask |= 1<<v
                if (mask,v) not in states:
                    states[mask,v] = pool.id()
                z = states[mask,v]
                dp.add((-e[u,v],z) if prev is None else (-prev,-e[u,v],z))
                u,prev = v,z
            assert succ[u]==root and mask.bit_count()==14
            dp.add((-prev,-e[u,root]))
        for same in (True,False):
            mode = [[-e[u,root], h[u,pred] if same else -h[u,pred]]
                    for u in V if u not in (root,pred)]
            digest = sha256()
            with Minisat22(bootstrap_with=F+R+mode+list(sorted(dp))) as db:
                for step,c in enumerate(lemmas+proof+[[]],1):
                    assert not db.propagate(assumptions=[-x for x in c])[0], (q,root,same,step)
                    digest.update((" ".join(map(str,c))+" 0\n").encode())
                    if not c or not db.add_clause(c,no_return=False):
                        break
                else:
                    raise AssertionError("no contradiction")
            print("rooted checked UNSAT", (q,p), "root cycle",q if root==0 else p,
                  "in-neighbors","same" if same else "different",
                  "DP clauses",len(dp),"RUP steps",step,"hash",digest.hexdigest()[:16],
                  "elapsed",round(monotonic()-start,2),flush=True)

for q in range(3,8):
    pair(q)
```
