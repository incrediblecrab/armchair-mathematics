```python
from itertools import combinations, combinations_with_replacement
from functools import cache
from time import monotonic
from threading import Timer
from math import comb
from pysat.solvers import Solver

# Warm-start on 27, then test 28. The SAT instances do not require any
# suffix edge, rotation, twin, or agreement with a warm start.
start = monotonic()
parent = [int(x,16) for x in
          "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def features(R):
    # Right-start even: largest possible minimum at fixed maximum.
    # Left-start odd: smallest possible maximum at fixed minimum.
    n = len(R)
    full = (1<<n)-1
    B = [full ^ r ^ (1<<i) for i,r in enumerate(R)]
    t = [(B[j]&((1<<j)-1)).bit_length()-1 for j in range(n)]
    H = {}
    for m in range(3,10):
        add = [0]*n
        if m%2:
            for j,i in enumerate(t):
                if i>=0:
                    add[i] |= 1<<j
            t = [n]*n
            available = 0
            for i in reversed(range(n)):
                z = B[i] & available
                if z:
                    t[i] = (z & -z).bit_length()-1
                available |= add[i]
        else:
            for i,j in enumerate(t):
                if j<n:
                    add[j] |= 1<<i
            t = [-1]*n
            available = 0
            for j in range(n):
                t[j] = (B[j] & available).bit_length()-1
                available |= add[j]
            if m in (6,8):
                H[m] = sum(1<<j for j in range(n) if t[j]>=0)
    if min(t)<n:
        return None
    D = [0]*n
    for a in range(n):
        for b in bits(R[a] >> (a+1) << (a+1)):
            D[a] |= R[b] >> (b+1) << (b+1)
        for c in bits(D[a]):
            if c>a:
                D[c] |= 1<<a
    return H[6],H[8],D

def extend(R):
    f = features(R)
    if f is None:
        return None, (10000,10000)
    h,k,D = f
    n = len(R)
    full = (1<<n)-1
    z = 0
    for a in bits(k):
        z |= D[a]
    shared = sum((D[a]&k).bit_count() for a in bits(k))//2
    best = (10000,10000)
    for p in (n,*bits(h&~k)):
        f2 = h & ((1<<p)-1)
        active = k | f2 | (full >> (p+1) << (p+1))
        cost = shared+(active&z).bit_count()+sum(
            (D[a]&f2).bit_count() for a in bits(f2))//2
        best = min(best,(cost,k.bit_count()))
        if cost:
            continue
        r1 = r2 = k
        todo = active & ~k
        ok = True
        while todo and ok:
            level = todo & -todo
            cc = [0,0]
            side = 0
            while level:
                cc[side] |= level
                todo &= ~level
                nb = 0
                for a in bits(level):
                    nb |= D[a]
                if nb & cc[side]:
                    ok = False
                    break
                level = nb & todo
                side ^= 1
            if (cc[0]&f2) and (cc[1]&f2):
                ok = False
            if cc[0]&f2:
                cc.reverse()
            r1 |= cc[0]
            r2 |= cc[1]
        if ok:
            A = [r1<<2,r2<<2]+[(r<<2)|((r1>>i)&1)|(((r2>>i)&1)<<1)
                                 for i,r in enumerate(R)]
            return (A,p), best
    return None,best

def verify(A,p,tag):
    n = len(A)
    assert all(not ((a>>i)&1) for i,a in enumerate(A))
    assert all((A[a]>>b)&1 == (A[b]>>a)&1 for a,b in combinations(range(n),2))
    r = [[(A[a]>>b)&1 for b in range(n)] for a in range(n)]
    red = sum(r[a][b]&r[b][c]&r[c][d]&r[a][d]
              for a,b,c,d in combinations(range(n),4))
    ap = [0,0,0]
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        if not (r[a][i] or r[i][b] or r[b][h] or r[h][c] or
                r[c][g] or r[g][d] or r[d][f] or r[f][e]):
            ap[int(a<2)+int(b<2)] += 1
    suffix = [x>>2 for x in A[2:]]
    hh = []
    for m in (6,8):
        s = 0
        for t in combinations(range(n-2),m):
            w = [t[-1-i//2] if i%2==0 else t[i//2] for i in range(m)]
            if all(not ((suffix[a]>>b)&1) for a,b in zip(w,w[1:])):
                s |= 1<<t[-1]
        hh.append(s)
    assert tuple(hh)==features(suffix)[:2]
    q = min(bits(hh[0]&~(A[1]>>2)),default=n-2)
    print(tag,"N",n,"hex rows"," ".join(format(a>>(i+1),"x") for i,a in enumerate(A)),
          "red edges",sum(a.bit_count() for a in A)//2,
          "MC4",red,"/",comb(n,4),"AP9",ap,"/",comb(n,9),
          "H6/H8",[[i+3 for i in bits(s)] for s in hh],
          "p",None if q==n-2 else q+3,flush=True)
    assert red==sum(ap)==0 and p==q and not r[0][1]

def lift(base,labels):
    return [sum(1<<j for j,y in enumerate(labels) if (base[x]>>y)&1)
            for x in labels]

base = [0]*24
for a,b in combinations(range(24),2):
    if (parent[a]>>(b-a-1))&1:
        base[a] |= 1<<b
        base[b] |= 1<<a

def warms(N,previous,seconds):
    n = N-2
    pool = {}
    checked = valid = 0
    t0 = monotonic()
    def cases():
        if previous is not None:
            # Remove the two leftmost vertices after duplicating any one
            # vertex; these are only phase hints, not constraints.
            for a in range(len(previous)):
                labels = [i for i in range(len(previous)) for _ in range(1+(i==a))]
                yield lift(previous,labels[2:])
        for shift in range(24):
            for direction in (-1,1):
                order = [(shift+i*direction)%24 for i in range(24)]
                for dup in combinations_with_replacement(range(24),n-24):
                    labels = [x for i,x in enumerate(order) for _ in range(1+dup.count(i))]
                    yield lift(base,labels)
    for R in cases():
        checked += 1
        result,key = extend(R)
        if result is not None:
            verify(*result,"warm witness")
            print("warm suffixes",checked,flush=True)
            return result[0],[R]
        if key[0]<10000:
            valid += 1
            pool.setdefault(key,[])
            if len(pool[key])<4:
                pool[key].append(R)
        if monotonic()-t0>seconds:
            break
    hints = [R for k in sorted(pool) for R in pool[k]][:18]
    print("N",N,"warm suffixes",checked,"avoiding",valid,
          "best forced-row conflict score",min(pool,default=None),flush=True)
    return None,hints

def symbolic(N,hints,stop):
    S = range(2,N)
    es = list(combinations(range(N),2))
    E = {ab:i+1 for i,ab in enumerate(es)}
    C = []
    nv = len(E)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def neg(x):
        return not x if type(x) is bool else -x
    def add(*xs):
        if not any(x is True for x in xs):
            C.append([x for x in xs if x is not False])
    @cache
    def path(m,a,b):
        if b-a+1<m: return False
        if m==1: return True
        if m%2: old,inner = path(m,a,b-1),path(m-1,a+1,b)
        else: old,inner = path(m,a+1,b),path(m-1,a,b-1)
        x = -E[a,b]
        if old is False and inner is True: return x
        q = fresh()
        add(neg(old),q); add(-x,neg(inner),q)
        add(-q,old,x); add(-q,old,inner)
        if m>=3: add(-q,path(m-2,a,b))
        return q
    h = {j:path(6,2,j) for j in S}
    k = {j:path(8,2,j) for j in S}
    for a,b in combinations(S,2):
        add(E[a,b],neg(path(8,a+1,b)))
    add(-E[0,1])
    # Z_j: a D-neighbour of H8. Both rows must be blue to Z_j.
    Z = {j:fresh() for j in S}
    for j in S:
        for u in (0,1):
            add(E[u,j],neg(k[j]))
            add(-Z[j],-E[u,j])
    for a,c in combinations(S,2):
        if c==a+1: continue
        d = fresh()
        for b in range(a+1,c):
            add(-E[a,b],-E[b,c],d)
        for b in S:
            if b<a: add(-d,-E[b,a],-E[b,c])
            if b>c: add(-d,-E[a,b],-E[c,b])
        for u in (0,1):
            add(-d,-E[u,a],-E[u,c])
        add(-d,neg(k[a]),Z[c])
        add(-d,neg(k[c]),Z[a])
    for a,b,c,d in combinations(S,4):
        add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

    # Exact least-p split, factored into a prefix OR, including none.
    seen = False
    flags = {}
    for j in S:
        hit = fresh()
        add(-hit,h[j]); add(-hit,-E[1,j]); add(hit,neg(h[j]),E[1,j])
        if j>=7:
            first = flags[j] = fresh()
            add(-first,hit); add(-first,neg(seen)); add(first,-hit,seen)
        add(neg(seen),E[0,j],E[1,j])
        add(neg(seen),-Z[j])
        for i in range(2,j):
            add(-Z[j],neg(h[i]),E[1,i])
        nxt = fresh()
        add(neg(seen),nxt); add(-hit,nxt); add(-nxt,seen,hit)
        seen = nxt
    flags[N] = -seen
    add(*flags.values())
    print("N",N,"unrestricted vars/clauses/branches",nv,len(C),len(flags),flush=True)

    def decode(s):
        model = set(s.get_model())
        A = [0]*N
        for (a,b),x in E.items():
            if x in model:
                A[a] |= 1<<b
                A[b] |= 1<<a
        p, = [j for j,l in flags.items() if l in model]
        verify(A,p-2,"symbolic witness")
        return A

    with Solver(name="mcb",bootstrap_with=C) as s:
        def solve(ass,seconds):
            tm = Timer(max(.02,min(seconds,stop-monotonic())),s.interrupt)
            tm.start()
            try:
                return s.solve_limited(assumptions=ass,expect_interrupt=True)
            finally:
                tm.cancel(); tm.join(); s.clear_interrupt()
        # Relax every failed hint core; no core is treated as an UNSAT
        # certificate for a p branch. Finish with unrestricted branches.
        hint_stop = monotonic()+.36*max(0,stop-monotonic())
        for R in hints:
            if monotonic()>=hint_stop: break
            ass = [E[a,b] if (R[a-2]>>(b-2))&1 else -E[a,b]
                   for a,b in combinations(S,2)]
            s.set_phases(ass)
            while ass and monotonic()<hint_stop:
                ans = solve(ass,.45)
                if ans is True: return decode(s)
                if ans is None: break
                core = set(s.get_core() or [])
                if not core: break
                ass = [z for z in ass if z not in core]
        dead = []
        order = [N]+sorted((p for p in flags if p!=N),key=lambda p:min(p-7,N-1-p))
        for p in order:
            if monotonic()>=stop: break
            sl = max(.15,(stop-monotonic())/(len(order)-order.index(p)))
            ans = solve([flags[p]],sl)
            print("N",N,"p",None if p==N else p+1,
                  {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],flush=True)
            if ans is True: return decode(s)
            if ans is False: dead.append(p)
        print("N",N,"resolved UNSAT branches",dead,"of",len(flags),
              "conflicts",s.accum_stats()["conflicts"],flush=True)
    return None

prev,hints = warms(27,None,8)
if prev is None:
    prev = symbolic(27,hints,start+58)
ans,hints = warms(28,prev,18)
if ans is None:
    ans = symbolic(28,hints,start+252)
print("verified avoiding 27:",prev is not None,"verified avoiding 28:",ans is not None,
      "elapsed",round(monotonic()-start,2),flush=True)
```
