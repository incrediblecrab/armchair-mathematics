```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

# Test arbitrary rim lengths at larger interior order. Share certificates
# across different fan words as well as across center masks.
t0 = monotonic()
deadline = t0 + 270
words = ("0","1","00","01","10","000","010","0000")
colors = range(4)
pairs = tuple(combinations(colors,2))

def cap(x):
    return 15 if x.bit_count() >= 3 else x

@lru_cache(None)
def fan(w,h,a,b):
    # All internal rim demands are checked. A marked triangle gets its
    # missing fourth color, which saturates all three corners simultaneously.
    rows = set()
    for mid in product(colors,repeat=len(w)-1):
        cs = (a,)+mid+(b,)
        seen = [(1<<h) for _ in cs]
        hub = 0
        for c in cs: hub |= 1<<c
        for i,mark in enumerate(w):
            x,y = cs[i:i+2]
            seen[i] |= 1<<y
            seen[i+1] |= 1<<x
            if mark=="1":
                m = (1<<h)|(1<<x)|(1<<y)
                if m.bit_count()!=3: break
                z = 15^m
                hub |= z
                seen[i] |= z
                seen[i+1] |= z
        else:
            if all(cap(z)==15 for z in seen[1:-1]):
                rows.add((cap(hub),cap(seen[0]),cap(seen[-1])))
    return tuple(sorted(s for s in rows if not any(s!=r and
                 all(x|y==x for x,y in zip(r,s)) for r in rows)))

def cores(k):
    for g in nx.graph_atlas_g():
        if len(g)!=k or not nx.is_connected(g): continue
        E = set(tuple(sorted(e)) for e in g.edges())
        tri = tuple(t for t in combinations(range(k),3)
                    if all(e in E for e in combinations(t,2)))
        aut = [p for p in permutations(range(k))
               if all(tuple(sorted((p[u],p[v]))) in E for u,v in E)]
        orders = []
        for v in range(k):
            row = sorted(g[v])
            orders.append([(row[0],)+q for q in permutations(row[1:])])
        seen = set()
        for rot in product(*orders):
            unused = {(v,u) for v,row in enumerate(rot) for u in row}
            faces = []
            while unused:
                dart = min(unused)
                u,v = dart
                walk = []
                while (u,v) in unused:
                    unused.remove((u,v))
                    walk.append(u)
                    u,v = v,rot[v][(rot[v].index(u)+1)%len(rot[v])]
                assert (u,v)==dart
                faces.append(tuple(walk))
            if len(faces)!=2-k+len(E): continue
            for i,w in enumerate(faces):
                inside = faces[:i]+faces[i+1:]
                if sorted(tuple(sorted(f)) for f in inside)!=list(tri): continue
                p = len(w)
                dih = [tuple((j+s*a)%p for a in range(p))
                       for j in range(p) for s in (1,-1)]
                key = min(tuple(pm[w[j]] for j in d) for pm in aut for d in dih)
                if key in seen: continue
                seen.add(key)
                sym = [d for d in dih if any(all(pm[w[j]]==w[d[j]] for j in range(p))
                                              for pm in aut)]
                yield tri,w,sym

def skeletons(k,tri,w,sym):
    p = len(w)
    for sz in range(2,p+1):
        for cut in combinations(range(p),sz):
            if min(tuple(sorted(d[j] for j in cut)) for d in sym)!=cut: continue
            arcs = [tuple(w[(a+j)%p] for j in range((b-a)%p+1))
                    for a,b in zip(cut,cut[1:]+cut[:1])]
            if any(len(set(q))!=len(q) for q in arcs): continue
            # Transition k+i is at the END of the fan for w[cut[i]].
            fans = [(w[a],k+(i-1)%sz,k+i) for i,a in enumerate(cut)]
            fs = list(tri)+[(u,v,k+i) for i,q in enumerate(arcs)
                            for u,v in zip(q,q[1:])]
            yield cut,fans,fs

def expand(nt,fans,fs,ws):
    nxt = nt
    F = list(fs)
    marked = set()
    rim = []
    for (h,a,b),w in zip(fans,ws):
        chain = [a,*range(nxt,nxt+len(w)-1),b]
        nxt += len(w)-1
        rim.extend(chain[:-1])
        for i,t in enumerate(w):
            if t=="1": marked.add(len(F))
            F.append((h,chain[i],chain[i+1]))
    return nxt,F,marked,rim

def valid(nt,fans,fs,ws):
    n,F,_,rim = expand(nt,fans,fs,ws)
    if len(rim)<4: return False
    faces = F+[(n,a,b) for a,b in zip(rim,rim[1:]+rim[:1])]
    if len(faces)!=2*(n+1)-4 or len(set(tuple(sorted(f)) for f in faces))!=len(faces):
        return False
    E = Counter(tuple(sorted(e)) for f in faces for e in combinations(f,2))
    if any(z!=2 for z in E.values()): return False
    N = [set() for _ in range(n+1)]
    for u,v in E:
        N[u].add(v); N[v].add(u)
    if min(map(len,N))<4 or any(len(N[u]&N[v])!=2 for u,v in E): return False
    for v in range(n+1):
        link = nx.Graph()
        for f in faces:
            if v in f: link.add_edge(*(u for u in f if u!=v))
        if not nx.is_connected(link) or any(d!=2 for u,d in link.degree()): return False
    return True

def witness(nt,fans,fs,ws,marks):
    n,F,M,rim = expand(nt,fans,fs,ws)
    M.update(marks)
    N = [set() for _ in range(n)]
    for f in F:
        for u,v in combinations(f,2):
            N[u].add(v); N[v].add(u)
    X = [tuple(range(4*v+1,4*v+5)) for v in range(n)]
    rainbow = [4*n+1+i for i in range(len(F))]
    good = [4*n+len(F)+1+i for i in range(n)]
    virtual = good[-1]+1
    C = list(X)+[(X[0][0],),(-X[1][2],),(-X[1][3],),(-X[2][3],)]
    for v in range(n):
        for c,d in pairs:
            C.append((-X[v][c],-X[v][d]))
            C.append([-good[v]]+[X[u][j] for u in N[v] for j in (c,d)])
    for z,f in list(zip(rainbow,F))+[(virtual,f) for f in fans]:
        for u,v in combinations(f,2):
            for c in colors: C.append((-z,-X[u][c],-X[v][c]))
    touched = {v for i in M for v in F[i]}
    mandatory = [rainbow[i] for i in M]+[good[v] for v in range(n) if v not in touched]
    # Extra conditions only guide the search; the last call is unrestricted.
    with Minisat22(bootstrap_with=C) as s:
        for extra in ([virtual]+rainbow+good, [virtual]+rainbow[:len(fs)]+good,
                      [virtual]+rainbow[:len(fs)], rainbow+good, []):
            if s.solve(assumptions=mandatory+extra): break
        else: return None
        m = s.get_model()
        col = [next(c for c,z in enumerate(xs) if m[z-1]>0) for xs in X]
    seen = [{col[u] for u in q} for q in N]
    for i in M:
        z, = set(colors)-{col[u] for u in F[i]}
        for v in F[i]: seen[v].add(z)
    assert all(len(q)>=3 for q in seen)
    return col

def certify(k,tri,w,cut,fans,fs):
    p,q = len(fans),len(fs)
    nt = k+p
    # Each fan has eight categorical choices; every other triangular face
    # has an ordinary marking bit. Exclude invalid single-edge fan patterns.
    Y = [tuple(range(8*i+1,8*i+9)) for i in range(p)]
    Z = tuple(range(8*p+1,8*p+q+1))
    C = list(Y)+[(-u,-v) for row in Y for u,v in combinations(row,2)]
    total = 0
    valid_flags = []
    for flags in product((False,True),repeat=p):
        if valid(nt,fans,fs,["00" if f else "0" for f in flags]):
            total += 2**(p-sum(flags)+q)*6**sum(flags)
            valid_flags.append(flags)
        else:
            C.append([z for f,row in zip(flags,Y) for z in (row[:2] if f else row[2:])])
    if not total: return 0,0
    fixed = [set() for _ in range(nt)]
    for f in fs:
        for u,v in combinations(f,2):
            fixed[u].add(v); fixed[v].add(u)
    for h,a,b in fans:
        for v in (a,b): fixed[h].add(v); fixed[v].add(h)
    count = 0
    with Minisat22(bootstrap_with=C) as left:
        while left.solve():
            if monotonic()>deadline: return total,None
            pos = set(x for x in left.get_model() if x>0)
            sel = [next(i for i,z in enumerate(row) if z in pos) for row in Y]
            marks = {i for i,z in enumerate(Z) if z in pos}
            ws = [words[i] for i in sel]
            col = witness(nt,fans,fs,ws,marks)
            if col is None:
                n,F,M,rim = expand(nt,fans,fs,ws)
                M.update(marks)
                print("CANDIDATE",dict(k=k,core=tri,walk=w,cut=cut,words=ws,
                      rim=rim,faces=F,marked=[F[i] for i in sorted(M)]),flush=True)
                raise SystemExit
            base = [cap(sum(1<<d for d in {col[u] for u in row})) for row in fixed]
            R = {i for i,f in enumerate(fs) if len({col[v] for v in f})==3}
            assert marks<=R
            # Piece obligations: start with this verified assignment, then
            # drop demands without ever losing saturation at a terminal.
            supplies = []
            nxt = nt
            alternatives = []
            for f,word in zip(fans,ws):
                h,a,b = f
                cs = [col[a],*col[nxt:nxt+len(word)-1],col[b]]
                nxt += len(word)-1
                A,B = (1<<col[h])|(1<<cs[1]),(1<<col[h])|(1<<cs[-2])
                H = sum(1<<c for c in set(cs))
                for i,t in enumerate(word):
                    if t=="1":
                        missing, = set(colors)-{col[h],cs[i],cs[i+1]}
                        H |= 1<<missing
                        if i==0: A |= 1<<missing
                        if i+1==len(word): B |= 1<<missing
                supplies.append([cap(H),cap(A),cap(B)])
                alternatives.append([fan(other,*(col[v] for v in f)) for other in words])
            P = marks.copy()
            def full():
                s = base.copy()
                for f,row in zip(fans,supplies):
                    for v,z in zip(f,row): s[v] |= z
                for i in P:
                    for v in fs[i]: s[v]=15
                return all(cap(z)==15 for z in s)
            assert full()
            for i in sorted(marks):
                P.remove(i)
                if not full(): P.add(i)
            for row in supplies:
                for j in range(3):
                    # Try zero first, then all proper saturated-mask subsets.
                    orig = row[j]
                    for val in sorted((i for i in range(16) if i&orig==i and cap(i)==i),
                                      key=lambda i:(i.bit_count(),i)):
                        row[j]=val
                        if full(): break
                    else: raise AssertionError
            assert full()
            clause = [-Z[i] for i in P]+[Z[i] for i in set(range(q))-R]
            for i,need in enumerate(supplies):
                allowed = {j for j,T in enumerate(alternatives[i]) if any(
                    all(x|y==x for x,y in zip(row,need)) for row in T)}
                assert sel[i] in allowed
                clause.extend(z for j,z in enumerate(Y[i]) if j not in allowed)
            left.add_clause(clause)
            count += 1
    return total,count

for k in (2,3,4,5):
    totals = [0,0,0,0,0]
    for ci,(tri,w,sym) in enumerate(cores(k)):
        sub = [0,0,0,0]
        for cut,fans,fs in skeletons(k,tri,w,sym):
            total,count = certify(k,tri,w,cut,fans,fs)
            if count is None:
                print("budget; incomplete skeleton",k,ci,w,cut,"completed totals",totals,
                      "current-core completed",sub,flush=True)
                raise SystemExit
            if count:
                sub[0]+=1; sub[1]+=total; sub[2]+=count; sub[3]=max(sub[3],count)
        totals[0]+=1
        for j in range(3): totals[j+1]+=sub[j]
        totals[4]=max(totals[4],sub[3])
        print("k,core,outer walk, verified skeletons/representative configurations/boxes/max",
              k,ci,w,sub,"seconds",round(monotonic()-t0,1),flush=True)
    print("COMPLETE k,cores,skeletons,configurations,boxes,max",k,*totals,flush=True)
```
