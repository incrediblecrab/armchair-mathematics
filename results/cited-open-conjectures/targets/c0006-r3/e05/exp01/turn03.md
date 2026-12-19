```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

start = monotonic()
deadline = start + 280
N = 26
V = range(N)
pairs = list(combinations(V, 2))
F = []
nv = 0

def new():
    global nv
    nv += 1
    return nv

zero = new()
F.append([-zero])

def OR(xs):
    if not xs:
        return zero
    if len(xs) == 1:
        return xs[0]
    z = new()
    F.extend([[-x, z] for x in xs])
    F.append([-z, *xs])
    return z

def count(xs, cap):
    if len(xs) < 2:
        return list(xs)
    n = len(xs)//2
    a, b = count(xs[:n], cap), count(xs[n:], cap)
    o = [new() for _ in range(min(cap, len(xs)))]
    for i in range(len(a)+1):
        for j in range(min(len(b), len(o)-i)+1):
            s = i+j
            if s:
                F.append(([-a[i-1]] if i else []) +
                         ([-b[j-1]] if j else []) + [o[s-1]])
            if s < len(o):
                F.append(([a[i]] if i < len(a) else []) +
                         ([b[j]] if j < len(b) else []) + [-o[s]])
    return o

def exact(o, k):
    return ([o[k-1]] if k else []) + ([-o[k]] if k < len(o) else [])

# Stronger cyclic ranks with no loss of colourings:
# For a directed red edge u->v let p(u,v) be the largest h for which
# every red path length 1,...,h occurs clockwise on that arc from u to v.
# p(u,v)+p(v,u)<=6, since otherwise two such paths close an MC7.
# For a clockwise red triangle a,b,c, p(a,c)>=1+max(p(a,b),p(b,c)):
# append/prepend the other edge, and use ac for length 1.
# Likewise p(b,a)>=1+p(c,a) and p(c,b)>=1+p(c,a).
# Thus (p(u,v)+6-p(v,u))/2 strictly increases by >=1 from either
# subarc of the triangle to its containing arc. Round these midpoints
# away from 3 (floor below 3, ceil above 3); this preserves gaps >=1.
# The resulting ranks are integers 1..5 and r(u,v)+r(v,u)=6.
X, cls, ge = {}, {}, {}
for u,v in pairs:
    x = X[u,v] = X[v,u] = new()
    g = [new() for _ in range(5)]
    opts = [x, *g]
    F.append(opts)
    F.extend([[-a,-b] for a,b in combinations(opts,2)])
    for a,b,gs in ((u,v,g), (v,u,g[::-1])):
        cls[a,b] = gs
        ge[a,b] = [-x] + [OR(gs[h:]) for h in range(1,5)]

for a,b,c in combinations(V,3):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        # r(u,v)+r(v,w)<=5 whenever wu is red.
        for h in range(1,6):
            F.append([X[w,u], -ge[u,v][h-1], -ge[v,w][5-h]])

for a,b,c,d,e in combinations(V,5):
    F.append([-X[a,e],-X[b,e],-X[b,d],-X[c,d]])

# Exact compact red MC7 clauses: all increasing red paths of length
# five force their endpoint literal, then test the sixth and closing edges.
P = {}
for i in V:
    for j in range(i+1,N):
        P[i,j,1] = -X[i,j]
        for h in range(2,min(5,j-i)+1):
            z = P[i,j,h] = new()
            for u in range(i+h-1,j):
                F.append([-P[i,u,h-1], X[u,j], z])
        if j-i >= 6:
            for u in range(i+5,j):
                F.append([-P[i,u,5], X[u,j], X[i,j]])
for s in combinations(V,7):
    if all((s[i]-s[i-1]) % N >= 3 for i in range(7)):
        F.append([X[s[i-1],s[i]] for i in range(7)])

D, sizes = [], []
for v in V:
    order = [(v+j)%N for j in range(1,N)]
    d = count([X[v,w] for w in order],20)
    D.append(d)
    F.extend([[d[4]],[-d[19]]])
    vs = []
    for h in range(5):
        z = count([cls[v,w][h] for w in order],5)
        F.extend([[-z[4]],[d[5],z[3]]])
        vs.append(z)
    sizes.append(vs)

# Rank displacement. If r(v,w)<=r, at most 4(r-1) earlier red
# neighbours of v have smaller rank; all other earlier red neighbours
# are blue neighbours of w. Use the analogous bound on the suffix.
def prefix_table(lits, cap):
    rows = [[-zero]]
    for x in lits:
        old = rows[-1]
        row = [-zero]
        for t in range(1,min(cap,len(old))+1):
            a = old[t] if t < len(old) else zero
            b = old[t-1]
            z = new()
            F.extend([[-a,z],[-x,-b,z],[-z,a,x],[-z,a,b]])
            row.append(z)
        rows.append(row)
    return rows

for v in V:
    cw = [(v+j)%N for j in range(1,N)]
    for reverse in (False,True):
        order = cw[::-1] if reverse else cw
        pref = prefix_table([X[v,w] for w in order],19)
        for i,w in enumerate(order):
            for r in range(1,6):
                t = ge[w,v] if reverse else ge[v,w]
                # In the reversed order use complementary rank 6-r(v,w).
                for d in range(5,min(19,i-4*(r-1)-1)+1):
                    need = i-4*(r-1)-d
                    enough = pref[i][need] if need < len(pref[i]) else zero
                    F.append([D[w][d], enough, X[v,w]] +
                             ([t[r]] if r < 5 else []))

excess = count([q for d in D for q in d[5:19]],15)
deficit = count([-z[k] for vs in sizes for z in vs for k in range(4)],15)
high = count([d[5] for d in D],15)

# AP5 column/row slot count. Each middle edge has both a smaller and
# a larger left neighbour in its column. No row has two middle edges.
slots, middles = [], [[] for _ in V]
for j in range(1,N):
    col = [X[i,j] for i in range(j)]
    slots.extend(count(col,2))
    for i in range(1,j-1):
        middles[i].append(-OR([-col[i],-OR(col[:i]),-OR(col[i+1:])]))
for row in middles:
    if row:
        o = count(row,2)
        slots.append(o[0])
        if len(o)>1:
            F.append([-o[1]])
assert len(slots)==72
missing = count([-s for s in slots],8)

hint25 = {(i,j) for i,j in pairs if j<25 and j-i<=3}
hint25.update((i-1,j-1) for i,j in [(1,5),(1,24),(2,24),(2,25)])
hint25.difference_update((i-1,j-1) for i,j in [(2,4),(2,5),(21,24),(22,24)])
hint = [X[i,j] if (i,j) in hint25 or (j==25 and j-i<=3) else -X[i,j]
        for i,j in pairs]

def check_model(model,m):
    pos = set(model)
    blue = {(i,j) for i,j in pairs if X[i,j] in pos}
    mc = ap = n7 = n5 = 0
    for s in combinations(V,7):
        n7 += 1
        mc += ((s[0],s[-1]) not in blue and
               all((a,b) not in blue for a,b in zip(s,s[1:])))
    for a,b,c,d,e in combinations(V,5):
        n5 += 1
        ap += all(q in blue for q in ((a,e),(b,e),(b,d),(c,d)))
    print("SAT: 1-based blue edges",sorted((i+1,j+1) for i,j in blue),flush=True)
    print("blue, MC7/tested, AP5/tested:",len(blue),mc,n7,ap,n5,flush=True)
    assert (len(blue),mc,n7,ap,n5)==(m,0,657800,0,65780)

def check_rup(units,proof,stop):
    added = 0
    with Solver(name="m22",bootstrap_with=F) as C:
        for x in units:
            C.add_clause([x])
        for line in proof + ["0"]:
            if line.startswith("d"):
                continue
            q = list(map(int,line.split()))
            assert q.pop()==0
            ok,_ = C.propagate(assumptions=[-x for x in q])
            if ok:
                return "NOT RUP at addition "+str(added+1)
            added += 1
            if not q:
                return "RUP checked to empty: "+str(added)+" additions"
            C.add_clause(q)
            if added%1000==0 and monotonic()>stop:
                return "checker timed out after "+str(added)+" additions"
    raise AssertionError("missing empty clause")

print("shared base variables, clauses, setup seconds:",
      nv,len(F),round(monotonic()-start,2),flush=True)
for m,budget in [(65,48),(66,48),(72,28),(67,26),(71,22),(68,20),(70,20),(69,20)]:
    if deadline-monotonic()<5:
        break
    e = 2*m-130
    units = exact(missing,72-m)+exact(excess,e)+exact(deficit,e)+[-high[e]]
    units += [-d[5+e] for d in D]
    if e==0:
        units += [z[3] for vs in sizes for z in vs]
    if m==72:
        units += slots
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as S:
        for q in units:
            S.add_clause([q])
        S.set_phases(hint)
        timer = Timer(max(1,min(budget,deadline-monotonic()-2)),S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("m",m,"status",ans,"conflicts",S.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            check_model(S.get_model(),m)
            break
        proof = S.get_proof() if ans is False else None
    if proof is not None:
        digest = sha256(("\n".join(proof)+"\n").encode()).hexdigest()
        print("m",m,"raw proof lines",len(proof),"sha256",digest,flush=True)
        print("m",m,check_rup(units,proof,min(deadline,monotonic()+52)),flush=True)
```
