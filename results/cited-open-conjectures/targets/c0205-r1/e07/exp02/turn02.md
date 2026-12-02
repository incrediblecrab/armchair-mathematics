```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Audit the reduction to two degree classes without assuming a lower bound
# on the number of degree-four vertices. If t < min(x,y,4-z), delete Z and
# one endpoint of each X->Y arc: surviving X cannot reach surviving Y.
profiles = []
for x in range(16):
    for y in range(16-x):
        z = 15-x-y
        hmax = 9*(15+z)//10
        for t in range(min(x, y, max(0, 4-z)), hmax+1):
            for h in range(max(x,y)+5*z+t, hmax+1):
                profiles.append((x,y,z,t,h))
print("necessary (x,y,z,t,h) profiles:", profiles, flush=True)
assert profiles and all(z == 0 and 6 <= x <= 9 and t <= 5 and h <= 13
                        and 60+h-t <= 69 for x,y,z,t,h in profiles)

V = range(15)
E = [(u,v) for u in V for v in V if 0 < abs(u-v) <= 5]
A = {e:i for i,e in enumerate(E,1)}
G = [(2,7),(3,7),(3,8)]
J = [(14-u,14-v) for u,v in G]
P = set()
for k in range(4):
    for s in combinations(V,k):
        live = sorted(set(V)-set(s))
        for i in range(1,len(live)):
            left, right = set(live[:i]), set(live[i:])
            for L,R in ((left,right),(right,left)):
                P.add(tuple(a for (u,v),a in A.items() if u in L and v in R))
P = sorted(P,key=lambda c:(len(c),c))
expected = [
    "6b03a82666e35ba4d8e6422231f194864a5df8ef3f81becf81c8c6820a661400",
    "0501d5e2a7c064fdc401fd24d5c7ee09939edb119ca4a6f0b61012852a81789e",
    "ccecc8a9721d6be99c9bdc7cc98d0a67d636a2fe39699bc1f6b50336471498fe",
]

def build(b):
    p = IDPool(start_from=len(E)+1)
    X = [p.id() for v in V]
    H = {e:p.id() for e in E}
    T = {e:p.id() for e in E}
    f = []
    def cap(xs,k):
        f.extend(CardEnc.atmost(list(xs),bound=k,vpool=p,
                                encoding=EncType.seqcounter).clauses)
    def degree(xs,l):
        f.extend(list(c) for c in combinations(xs,len(xs)-3))
        f.extend(list(c)+[l] for c in combinations(xs,len(xs)-4))
        f.extend([-l]+[-a for a in c] for c in combinations(xs,5))
    for v in V:
        degree([a for (u,w),a in A.items() if u==v],X[v])
        degree([a for (u,w),a in A.items() if w==v],-X[v])
    cap(X,9)
    cap([-i for i in X],9)
    for (u,v),a in A.items():
        for w,i,j in [(H[u,v],-X[u],X[v]),(T[u,v],X[u],-X[v])]:
            f.extend([[-a,-i,-j,w],[-w,a],[-w,i],[-w,j]])
    cap(H.values(),13)
    cap(T.values(),5)
    cap(A.values(),69)
    for e in G:
        f.append([H[e] if e==G[b] else -A[e]])
    f.append([H[e] for e in J])
    f.extend([-A[e],-A[d]] for e,d in combinations(J,2))
    return p.top, f

def digest(nv,f):
    h = sha256(f"p cnf {nv} {len(f)}\n".encode())
    for c in f:
        h.update((" ".join(map(str,c))+" 0\n").encode())
    return h.hexdigest()

def verify(f,proof):
    # Ignore deletions: RUP remains sound with the old clauses retained.
    # This checker never searches or learns clauses by SAT solving.
    adds = 0
    with Minisat22(bootstrap_with=f) as ck:
        for line in proof:
            tok = line.split()
            if tok[0]=="d":
                continue
            nums = list(map(int,tok))
            assert nums[-1]==0 and 0 not in nums[:-1]
            c = nums[:-1]
            ok,_ = ck.propagate(assumptions=[-i for i in c])
            assert not ok, ("non-RUP addition",adds,c)
            adds += 1
            if not c:
                return adds
            ck.add_clause(c)
        assert not ck.propagate()[0], "no verified empty clause"
        return adds+1

for b in range(3):
    start = monotonic()
    nv,base = build(b)
    full = base + list(map(list,P))
    assert digest(nv,full)==expected[b]
    # First try the strictly weaker formula with *all* prefix cuts omitted.
    # If already contradictory, this gives a simpler refutation of the branch.
    chosen = full
    with Glucose4(bootstrap_with=base,with_proof=True) as g:
        g.conf_budget(2000)
        weak = g.solve_limited()
        if weak is False:
            chosen,proof = base,g.get_proof()
    if chosen is full:
        with Glucose4(bootstrap_with=full,with_proof=True) as g:
            assert g.solve() is False
            proof = g.get_proof()
    adds = verify(chosen,proof)
    print(dict(first=tuple(i+1 for i in G[b]),degree_only_SAT=weak,
               prefix_clauses_used=len(chosen)-len(base),
               verified_RUP_additions_including_empty=adds,
               formula_sha256=digest(nv,chosen),
               proof_sha256=sha256(("\n".join(proof)+"\n").encode()).hexdigest(),
               seconds=round(monotonic()-start,2)),flush=True)
```
