```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

F6 = [
 (0,1,2,3,4,5,6,10,11),(8,7,9,5,4,3,2,1,16),
 (11,12,13,14,15,9,7,8,0),(5,9,23,14,13,12,11,10,6),
 (0,17,18,19,20,21,22,31,32),(8,16,30,21,20,19,18,17,0),
 (25,26,27,37,43,42,41,40,39),(14,23,29,37,27,26,25,24,15),
 (0,32,33,52,53,54,55,56,57),(21,30,36,35,34,33,32,31,22),
 (29,28,38,39,40,41,42,43,37),(39,38,28,29,23,9,15,24,25),
 (34,35,45,46,47,48,49,50,44),(36,44,50,49,48,47,46,45,35),
 (57,51,34,44,36,30,16,1,0),(34,51,57,56,55,54,53,52,33)]
F7 = F6.copy()
for i,p in [(1,(9,5,4,3,2,1,16,30,21)),(2,(0,11,12,13,14,15,24,25,39)),
            (5,(21,20,19,18,17,0,8,7,9)),(11,(39,38,28,29,23,9,7,8,0))]:
    F7[i] = p
F9 = [
 (11,12,13,14,25,24,40,41,0),(5,4,15,18,19,29,28,38,26),
 (27,37,43,42,41,40,24,25,14),(0,1,2,3,4,5,6,10,11),
 (26,27,14,13,12,11,10,6,5),(19,18,17,0,8,7,9,23,29),
 (15,20,21,22,31,32,0,17,18),(56,55,35,36,30,16,1,51,34),
 (55,54,53,52,33,32,31,22,21),(4,3,46,45,35,55,21,20,15),
 (38,39,0,41,42,43,37,27,26),(39,38,28,29,23,9,7,8,0),
 (34,44,50,49,48,47,0,57,56),(1,0,47,48,49,50,44,34,51),
 (0,32,33,52,53,54,55,56,57),(3,2,1,16,30,36,35,45,46)]

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def add(H,u,v):
    H[u] |= 1<<v
    H[v] |= 1<<u

def key(u,v):
    return min(u,v),max(u,v)

def rimgraph(F):
    H = [0]*58
    path = {}
    for p in F:
        for i,u in enumerate(p):
            v = p[i-1]
            if u and v:
                add(H,u,v)
        if 0 in p:
            k = p.index(0)
            q = p[k+1:]+p[:k]
            path[q[0]] = q
    v = start = min(path)
    R = []
    while path:
        q = path.pop(v)
        R.extend(q[:-1])
        v = q[-1]
    assert v == start
    return H,R

def oracle(H):
    @lru_cache(None)
    def a(s):
        if not s:
            return 0
        high = -1
        for u in bits(s):
            d = (s&H[u]).bit_count()
            if d <= 1:
                return 1+a(s & ~((1<<u)|H[u]))
            if d > high:
                high,piv = d,u
        comp = front = s & -s
        while front:
            t = 0
            for u in bits(front):
                t |= H[u]
            front = t&s&~comp
            comp |= front
        if comp != s:
            return a(comp)+a(s^comp)
        if high==2:
            return s.bit_count()//2
        t = s ^ (1<<piv)
        return max(a(t),1+a(t & ~H[piv]))
    return a

def levels(H,u,n):
    out = [1<<u]
    for _ in range(n):
        t = 0
        for v in bits(out[-1]):
            t |= H[v]
        out.append(t)
    return out

def oddg(H):
    return next((g for g in range(3,58,2)
                 if any(levels(H,u,g)[g] & (1<<u) for u in range(1,58))),None)

def run(F,seconds):
    deadline = monotonic()+seconds
    H,R = rimgraph(F)
    full = (1<<58)-2
    L = len(R)
    t = L//7
    assert sum(a.bit_count() for a in H)//2 == 72-t
    assert oddg(H) == 9
    # q >= t+9 is necessary for alpha<=24. If o disk faces are odd then
    # 7t+2q >= 4(q+1)+5o. Hence o<=t-6, with o congruent to t mod 2.
    need = t+9
    reach = [levels(H,u,6) for u in range(58)]
    loc,ends,idx,groups = [],[],{},[]
    for i,j in combinations(range(L),2):
        u,v = R[i],R[j]
        if u==v or (H[u]|reach[u][6]) & (1<<v):
            continue
        if t==6 and (j-i)%2==0:
            continue
        e = key(u,v)
        if e not in idx:
            idx[e] = len(ends)
            ends.append(e)
            groups.append([])
        groups[idx[e]].append(len(loc))
        loc.append((i,j,idx[e]))
    N = len(ends)
    Q = H.copy()
    for u,v in ends:
        add(Q,u,v)
    a = oracle(Q)
    universal = a(full)
    a.cache_clear()
    print("degree",t,"edges/arcs",N,len(loc),"relaxed alpha",universal,flush=True)
    if universal >= 25:
        print("EXCLUDED by universal trace",flush=True)
        return False

    st = Counter()
    rng = Random(197*t)
    with Solver(name='g4') as S:
        nv = N
        def alloc(k):
            nonlocal nv
            nv += k
            return list(range(nv-k+1,nv+1))
        def cardinal(lits,k,atleast):
            nonlocal nv
            enc = (CardEnc.atleast if atleast else CardEnc.atmost)(
                lits=lits,bound=k,top_id=nv,encoding=EncType.seqcounter)
            nv = max(nv,enc.nv)
            S.append_formula(enc.clauses)
        avar = [0]*len(loc)
        for e,gg in enumerate(groups,1):
            if len(gg)==1:
                avar[gg[0]] = e
            else:
                vv = alloc(len(gg))
                for h,z in zip(gg,vv):
                    avar[h] = z
                    S.add_clause([-z,e])
                S.add_clause([-e]+vv)
                for x,y in combinations(vv,2):
                    S.add_clause([-x,-y])
        for h,(i,j,e) in enumerate(loc):
            for l in range(h):
                p,q,_ = loc[l]
                if i<p<j<q or p<i<q<j:
                    S.add_clause([-avar[h],-avar[l]])
                    st['cross'] += 1
        cardinal(list(range(1,N+1)),need,True)
        D = [[[min((l for l in range(p,6,2) if reach[u][l]&(1<<v)),default=99)
               for v in range(58)] for u in range(58)] for p in (0,1)]
        for h,(u,v) in enumerate(ends):
            for l in range(h):
                x,y = ends[l]
                if min(D[0][u][x]+D[1][v][y],D[1][u][x]+D[0][v][y],
                       D[0][u][y]+D[1][v][x],D[1][u][y]+D[0][v][x]) <= 5:
                    S.add_clause([-h-1,-l-1])
                    st['odd_pairs'] += 1
        if t==7:
            # Every one of the >=9 corners of the UNIQUE odd face can be a
            # marked corner. An even-length rim arc cut off by a chord must
            # contain that face, hence each mark lies on or inside this arc.
            mark = alloc(L)
            for h,(i,j,e) in enumerate(loc):
                forbidden = (list(range(i+1,j)) if (j-i)%2
                             else list(range(i))+list(range(j+1,L)))
                for b in forbidden:
                    S.add_clause([-avar[h],-mark[b]])
            cardinal(mark,9,True)
        if t==9:
            # Mark a corner in each odd face. Along the circular word colors
            # alternate except at marked corners; nonincident chords join
            # unlike colors by face parity on either side. Use three
            # disjoint systems: each odd face has >=9 polygon corners and
            # there are <=3 odd faces, so greedy distinct choices suffice.
            cols,marks = [],[]
            for _ in range(3):
                c,m = alloc(L),alloc(L)
                cols.append(c)
                marks.append(m)
                S.add_clause([c[0]])
                cardinal(m,3,False)
                for i in range(L):
                    S.add_clause([m[i],c[i-1],c[i]])
                    S.add_clause([m[i],-c[i-1],-c[i]])
                for h,(i,j,e) in enumerate(loc):
                    S.add_clause([-avar[h],m[i],m[j],c[i],c[j]])
                    S.add_clause([-avar[h],m[i],m[j],-c[i],-c[j]])
            for i in range(L):
                for ma,mb in combinations(marks,2):
                    S.add_clause([-ma[i],-mb[i]])

        # Learn necessary trace cuts from actual 25-sets. Randomized
        # deletion shrinks the boundary support while preserving size 25.
        traces = set()
        rim = sorted(set(R))
        def cuts(T,n):
            a = oracle(T)
            A = a(full)
            if A>=25:
                for _ in range(n):
                    order = rim.copy()
                    rng.shuffle(order)
                    s = full
                    for u in order:
                        if a(s ^ (1<<u)) >= 25:
                            s ^= 1<<u
                    keep = sum(1<<u for u in rim if s&(1<<u))
                    # Each remaining rim vertex is compulsory in every
                    # size-25 set on s, by monotonicity of deletion.
                    z = tuple(e+1 for e,(u,v) in enumerate(ends)
                              if keep&(1<<u) and keep&(1<<v))
                    if z not in traces:
                        S.add_clause(list(z))
                        traces.add(z)
                        st['min_cut'] = min(st.get('min_cut',N),len(z))
            a.cache_clear()
            return A
        best = cuts(H,150)
        bestinfo = ([],9)
        status = "budget"
        while monotonic()<deadline:
            S.conf_budget(1800)
            ans = S.solve_limited()
            if ans is None:
                st['solver_restarts'] += 1
                continue
            if not ans:
                status = "EXACT UNSAT"
                break
            st['models'] += 1
            model = {z for z in S.get_model() if z>0}
            chosen = [e for e in range(N) if e+1 in model]
            rng.shuffle(chosen)
            T = H.copy()
            P = H.copy()
            used = {}
            rejected = 0
            for e in chosen:
                u,v = ends[e]
                add(P,u,v)
                w = levels(T,u,6)
                if w[6] & (1<<v):
                    bad = {e+1}
                    b = v
                    for k in range(5,-1,-1):
                        z = next(bits(T[b] & w[k]))
                        h = used.get(key(b,z))
                        if h is not None:
                            bad.add(h+1)
                        b = z
                    S.add_clause([-h for h in bad])
                    st['odd_walk_cuts'] += 1
                    rejected += 1
                else:
                    used[u,v] = e
                    add(T,u,v)
            # P need not be eligible, but its 25-sets still yield valid cuts.
            if rejected:
                cuts(P,3)
            A = cuts(T,6)
            if A < best:
                best = A
                bestinfo = ([loc[h][:2] for h in range(len(loc)) if
                             avar[h] in model and loc[h][2] in used.values()],oddg(T))
            if A <= 24:
                assert oddg(T)>=9 and len(used)>=need
                print("CANDIDATE",t,"previously printed host, delete 0; rim",R,
                      "selected corners",bestinfo,"n,A,score",57,A,171-7*A,flush=True)
                return True
        print("degree",t,status,"trace cuts",len(traces),"best legal alpha",best,
              "odd girth",bestinfo[1],"stats",dict(st),flush=True)
        return False

for F,secs in [(F6,48),(F7,80),(F9,117)]:
    if run(F,secs):
        break
```
