```python
from collections import Counter, defaultdict
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Minisat22

# Trim to [min,max] of the vertices of the tripod and the four hole faces.
# An omitted nonempty tail is represented by marking the new triangular cap.
# Restore its vertices successively, each with the missing color of the
# preceding triangle. This satisfies every possible marking in that tail.
# Two touched faces are at dual distance <= 12 through the patch. Crossing an
# edge increases the largest index by <= 2, so trimmed width is <= 3+24+1.
K = range(4)
T = list(product(K, repeat=2))
excluded = list(product((3,2,1), repeat=2))
hits = [sum(1<<j for j,(r,s) in enumerate(excluded) if p!=r and q!=s) for p,q in T]
ALL = (1<<9)-1
start = monotonic()

def bits(s):
    return sum(1<<i for i in set(s))

def mem(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def var(v,c):
    return 4*v+c+1

def triangles(n):
    return sorted([(0,1,2),(n-3,n-2,n-1)] +
                  [(i,i+d,i+3) for i in range(n-3) for d in (1,2)])

def edgepairs(t):
    return combinations(sorted(t),2)

def geometries(n):
    F = triangles(n)
    B = [bits(f) for f in F]
    inc = defaultdict(list)
    for i,f in enumerate(F):
        for e in edgepairs(f):
            inc[e].append(i)
    D = [set() for f in F]
    for i,j in inc.values():
        D[i].add(j)
        D[j].add(i)
    rev = [F.index(tuple(sorted(n-1-v for v in f))) for f in F]
    tips = 1 | (1<<(n-1))
    for c in range(len(F)):
        assert c!=rev[c]
        if c>rev[c]:
            continue
        arms = [(i,) for i in sorted(D[c])]
        Q = {c,*D[c]}
        W = bits(v for i in Q for v in F[i])
        if W.bit_count()!=6 or any(len(Q&D[i])!=1 for i in D[c]):
            continue
        def rec(k,Q,W):
            if k==3:
                if len({len(a) for a in arms})==3:
                    yield Q,W,tuple(arms)
                return
            yield from rec(k+1,Q,W)
            old = arms[k]
            if len(old)<4:
                for j in sorted(D[old[-1]]-Q):
                    if D[j]&Q=={old[-1]} and (B[j]&~W).bit_count()==1:
                        arms[k] = old+(j,)
                        yield from rec(k,Q|{j},W|B[j])
                        arms[k] = old
        for cut,W,ar in rec(0,Q,W):
            sides = defaultdict(int)
            for k,arm in enumerate(ar):
                for i in arm:
                    for j in D[i]-cut:
                        sides[j] |= 1<<k
            pool = []
            N = [set() for _ in range(n)]
            outer_edges = []
            for (u,v),(i,j) in inc.items():
                if i in cut and j in cut:
                    continue
                N[u].add(v)
                N[v].add(u)
                if i in cut or j in cut:
                    outer_edges.append((u,v))
                    continue
                side = sides.get(i,0)|sides.get(j,0)
                if side:
                    y, = set(F[i])-{u,v}
                    z, = set(F[j])-{u,v}
                    pool.append(((u,y,v,z),{i,j},side,B[i]|B[j]))
            if tips & ~(W | bits(v for h,pp,si,bb in pool for v in h)):
                continue
            L = defaultdict(list)
            for u,v in outer_edges:
                L[u].append(v)
                L[v].append(u)
            assert all(len(q)==2 for q in L.values())
            outer = [min(L)]
            outer.append(min(L[outer[0]]))
            while True:
                a,b = outer[-2:]
                z, = set(L[b])-{a}
                if z==outer[0]:
                    break
                assert z not in outer
                outer.append(z)
            assert len(outer)==len(cut)+2==len(L)
            for (h,p,si,b),(g,q,sj,d) in combinations(pool,2):
                if tips & ~(W|b|d) or p&q or (si|sj).bit_count()<2:
                    continue
                faces = tuple(F[i] for i in range(len(F)) if i not in cut|p|q)
                assert n-sum(map(len,N))//2+len(faces)+4==1
                yield (h,g),faces,N,(F[c],tuple(tuple(F[i] for i in a) for a in ar),tuple(outer))

def certify(n,holes,faces,N,st):
    R = bits(v for h in holes for v in h)
    nonrim = ((1<<n)-1)^R
    C = [[var(v,c) for c in K] for v in range(n)]
    C.extend([-var(v,i),-var(v,j)] for v in range(n) for i,j in combinations(K,2))
    h0 = holes[0]
    C.extend([[var(h0[0],0)],[var(h0[1],1)]])
    last = 4*n
    diag = []
    avoid = []
    for h in holes:
        for i,v in enumerate(h):
            C.extend([-var(v,c),-var(h[i-1],c)] for c in K)
        eq = []
        for i in (0,1):
            a,b = h[i],h[i+2]
            last += 1
            eq.append(last)
            for c in K:
                C.extend([[-last,-var(a,c),var(b,c)],[-var(a,c),-var(b,c),last]])
        diag.extend(eq)
        z = {}
        for j in (1,2,3):
            last += 1
            z[j] = last
            C.append([-last,eq[0] if j&2 else -eq[0],eq[1] if j&1 else -eq[1]])
        avoid.append(z)
    star = {}
    for v in mem(nonrim):
        last += 1
        star[v] = last
        t = min(len(N[v]),3)
        if t:
            for S in combinations(K,t-1):
                C.append([-last]+[var(w,c) for w in sorted(N[v]) for c in K if c not in S])
    mark = []
    on = [0]*n
    for i,f in enumerate(faces):
        last += 1
        mark.append(last)
        C.extend([-last,-var(v,c),-var(w,c)] for v,w in edgepairs(f) for c in K)
        for v in f:
            on[v] |= 1<<i
    choose = [(avoid[0][i],avoid[1][j]) for i,j in excluded]
    with Minisat22(bootstrap_with=C) as sol:
        # Split on whether a vertex touches a marked face. At a node,
        # enforce every still-markable triangle AND all not-yet-covered
        # stars. A witness then works for every mask represented by the node.
        def visit(covered,possible,need):
            st["nodes"] += 1
            if any(not (on[v]&possible) for v in mem(covered)):
                return None
            unknown = bits(v for v in mem(nonrim&~covered) if on[v]&possible)
            stars = nonrim & ~covered
            pins = [star[v] for v in mem(stars)]+[mark[i] for i in mem(possible)]
            while need:
                j = (need&-need).bit_length()-1
                st["solves"] += 1
                if sol.solve(assumptions=pins+list(choose[j])):
                    m = sol.get_model()
                    b0,b1,b2,b3 = (int(m[z-1]<0) for z in diag)
                    jt = 4*(2*b0+b1)+2*b2+b3
                    assert hits[jt]&(1<<j)
                    need &= ~hits[jt]
                    continue
                if not unknown:
                    return (possible,j)
                core = set(sol.get_core())
                mc = bits(i for i in mem(possible) if mark[i] in core)
                # If no conditional assumption in this core can be relaxed,
                # the saturated mask is an actual obstruction.
                cand = [v for v in mem(unknown) if star[v] in core or on[v]&mc]
                if not cand:
                    return (possible,j)
                v = max(cand,key=lambda v:(int(star[v] in core)+bool(on[v]&mc),
                                           (on[v]&mc).bit_count(),-len(N[v]),-v))
                fail = visit(covered|(1<<v),possible,need)
                if fail is not None:
                    return fail
                return visit(covered,possible&~on[v],need)
            return None
        return visit(0,(1<<len(faces))-1,ALL)

stats = Counter()
byw = {}
completed = []
for n in range(9,29):
    s = Counter()
    done = True
    for holes,faces,N,desc in geometries(n):
        if monotonic()-start>250:
            done = False
            break
        fail = certify(n,holes,faces,N,s)
        s["core geometries"] += 2
        s["core mark masks"] += 2*(1<<len(faces))
        if fail is not None:
            mask,j = fail
            print("APPARENT MISS",dict(width=n,center=desc[0],arms=desc[1],outer=desc[2],
                  holes=holes,faces=faces,marked=[faces[i] for i in mem(mask)],
                  excluded=excluded[j]),flush=True)
            raise SystemExit
    stats.update(s)
    byw[n] = s["core geometries"]
    if done:
        completed.append(n)
    print("width",n,"complete",done,dict(s),"elapsed",round(monotonic()-start,1),flush=True)
    if not done:
        break
print("completed",completed,"core geometries by width",byw,"totals",dict(stats))
```
