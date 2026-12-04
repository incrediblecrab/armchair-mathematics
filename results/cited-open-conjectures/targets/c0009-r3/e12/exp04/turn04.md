```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from hashlib import sha256
from math import comb
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

# Independently reconstruct the profile census, and proof-check every
# exclusion, not just the designated eight-doubling profile.
S, N = 19, 27
V = range(N)
pairs = list(combinations(V, 2))
traversals = ((0,6,1,5,2,4,3), (6,0,5,1,4,2,3))
start = monotonic()

def orbit(w):
    return {u[i:]+u[:i] for u in (w,w[::-1]) for i in range(S)}

# Five four-site windows starting at i,i+4,...,i+16 cover every
# site once and site i twice. Hence m_i=30-27-sum(the five deficits).
profiles = {}
seen = set()
for tail in combinations_with_replacement(range(S),5):
    u = (0,)+tail
    d = tuple(u.count(i) for i in range(S))
    if d in seen:
        continue
    seen.update(orbit(d))
    m = tuple(3-sum(d[(i+4*j)%S] for j in range(5)) for i in range(S))
    if min(m)<0:
        continue
    assert sum(m)==N and all(sum(m[(i+j)%S] for j in range(4))==6-d[i] for i in range(S))
    m = min(orbit(m))
    blue = sum(m[i]*m[j] for i,j in combinations(range(S),2) if 4<=j-i<=15)
    assert m not in profiles
    profiles[m] = blue

D = {0,4,5,9,10,14,15,18}
target = min(orbit(tuple(1+int(i in D) for i in range(S))))
cases = sorted((m for m,e in profiles.items() if e>=comb(22,2)),
               key=lambda m:(m!=target,min(m)==0,max(m),m))
print("profile orbits",len(profiles),"edge-filtered out",len(profiles)-len(cases),
      "to proof-check",len(cases),flush=True)

p = [[0]*N for _ in V]
for v,(i,j) in enumerate(pairs,1):
    p[i][j],p[j][i] = v,-v
trans = [cl for i,j,k in combinations(V,3)
         for cl in ([-p[i][j],-p[j][k],p[i][k]],[p[i][j],p[j][k],-p[i][k]])]

def audit(m):
    site = [s for s,k in enumerate(m) for _ in range(k)]
    R = [[min((s-t)%S,(t-s)%S)<=3 for t in site] for s in site]
    assert sum(not R[i][j] for i,j in pairs)==profiles[m]
    base = trans.copy()
    base.extend([p[i][j]] for i,j in pairs if site[i]==site[j])
    nv = len(pairs)
    cliques = {q for s in range(S) for q in combinations(
        [v for v in V if (site[v]-s)%S<4],6)}
    for q in sorted(cliques):
        assert all(R[x][y] for x,y in combinations(q,2))
        for y in q:
            xs = [x for x in V if x not in q and R[x][y]]
            for sign in (1,-1):
                nv += 1
                # If y ends q in this direction, no red neighbor x of y
                # can precede all of q: x,y then traverse the clique.
                base.append([nv]+[-sign*p[z][y] for z in q if z!=y])
                base.extend([-nv]+[-sign*p[x][z] for z in q] for x in xs)
    gates = []
    for c in range(S):
        nv += 1
        g = nv
        gates.append(g)
        opt = []
        for s in site:
            t = (s-c+3)%S-3
            if t<=0:
                nv += 1
                opt.append(((-nv,t),(nv,t+S)))
            else:
                opt.append(((0,t),))
        for i,j in pairs:
            for h,a in opt[i]:
                for k,b in opt[j]:
                    if abs(a-b)>3:
                        base.append([-g]+([-h] if h else [])+([-k] if k else [])
                                    +[p[i][j] if a<b else p[j][i]])

    bans = []
    orders = 0
    with Glucose4(bootstrap_with=base) as gen:
        for gate in gates:
            while gen.solve(assumptions=[gate]):
                orders += 1
                pos = set(gen.get_model())
                w = sorted(V,key=lambda j:sum(p[i][j] in pos for i in V if i!=j))
                left = [(i,) for i in V]
                right = left.copy()
                bad = set()
                for gap in range(1,N):
                    for i in range(N-gap):
                        j = i+gap
                        if R[w[i]][w[j]]:
                            f,g = (i,)+right[j],(j,)+left[i]
                            for t in (f,g):
                                if len(t)>=7:
                                    bad.add(tuple(w[k] for k in sorted(t[:7])))
                            if len(f)>len(left[i]):
                                left[i]=f
                            if len(g)>len(right[j]):
                                right[j]=g
                if not bad:
                    A = [[R[i][j] for j in w] for i in w]
                    redhits = [sum(all(A[q[a]][q[b]] for a,b in zip(u,u[1:]))
                                   for q in combinations(V,7)) for u in traversals]
                    bluehits = sum(all(not A[q[k]][q[(k+1)%5]] for k in range(5))
                                   for q in combinations(V,5))
                    print("candidate",m,[site[v] for v in w],redhits,bluehits,flush=True)
                    raise SystemExit
                for q in sorted(bad):
                    assert len(set(q))==7 and any(
                        all(R[q[a]][q[b]] for a,b in zip(u,u[1:])) for u in traversals)
                    clause = [-p[a][b] for a,b in zip(q,q[1:])]
                    bans.append(clause)
                    gen.add_clause(clause)
            gen.add_clause([-gate])

    # The proof instance includes no branch rejections or generator-learned
    # clauses. It explicitly requires at least one feasible cut.
    cnf = base + bans + [gates]
    with Glucose4(bootstrap_with=cnf,with_proof=True) as prover:
        assert not prover.solve()
        proof = prover.get_proof()
    added = 0
    digest = sha256()
    with Minisat22(bootstrap_with=cnf) as check:
        for line in proof:
            if line.startswith("d"):
                continue
            lits = list(map(int,line.split()))
            assert lits[-1]==0
            cl = lits[:-1]
            assert not check.propagate(assumptions=[-x for x in cl])[0]
            check.add_clause(cl)
            digest.update((line+"\n").encode())
            added += 1
        assert not check.propagate()[0]
    return orders,len(bans),added,digest.digest()

first_index = 0
tot = Counter()
byclass = Counter()
digest = sha256()
end = first_index
for idx in range(first_index,len(cases)):
    if monotonic()-start>248:
        break
    m = cases[idx]
    orders,bans,rup,d = audit(m)
    digest.update(bytes(m)+d)
    tot.update(profiles=1,cuts=S,orders=orders,checked_blockers=bans,checked_RUP=rup)
    byclass["empty" if min(m)==0 else "triples" if max(m)==3 else "single_double"] += 1
    end = idx+1
    if end==1 or end%250==0:
        print("through",end,dict(tot),"seconds",round(monotonic()-start,1),flush=True)
print("checked index range",first_index,end,"of",len(cases),
      "classes",dict(byclass),"totals",dict(tot),
      "profile/proof digest",digest.hexdigest(),"seconds",round(monotonic()-start,1),flush=True)
```
