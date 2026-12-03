```python
import itertools as it
import math
import random
import threading
import time
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def parts(q):
    def rec(a):
        if len(a) == q:
            yield a
        else:
            for j in range(max(a, default=-1)+2):
                yield from rec(a+(j,))
    return list(rec(()))

def patterns(q):
    pp = parts(q)
    perms = list(it.permutations(range(q)))
    def norm(a):
        d = {}
        return tuple(d.setdefault(x,len(d)) for x in a)
    orbit = {a:[norm(tuple(a[i] for i in p)) for p in perms] for a in pp}
    out = []
    for a in pp:
        for b in pp:
            if len(set(zip(a,b))) != q or min(zip(orbit[a],orbit[b])) != (a,b):
                continue
            parent = {}
            def find(x):
                while x in parent:
                    x = parent[x]
                return x
            for i,j in zip(a,b):
                u,v = find(i),find(~j)
                if u == v:
                    break
                parent[u] = v
            else:
                out.append(tuple(zip(a,b)))
    return out

def matching(rows, forced=()):
    n = len(rows)
    ans = [-1]*n
    owner = [-1]*n
    locked = 0
    for i,j in forced:
        if ans[i]!=-1 or owner[j]!=-1:
            return -1,None
        ans[i],owner[j] = j,i
        locked |= 1<<j
    def push(i):
        nonlocal seen
        q = rows[i] & ~seen
        while q:
            b = q & -q
            q ^= b
            if seen & b:
                continue
            seen |= b
            j = b.bit_length()-1
            if owner[j]<0 or push(owner[j]):
                owner[j],ans[i] = i,j
                return True
        return False
    for i in range(n):
        if ans[i]<0:
            seen = locked
            push(i)
    return n-ans.count(-1), ans

def transpose(B):
    C = [0]*len(B)
    for i,r in enumerate(B):
        for j in bits(r):
            C[j] |= 1<<i
    return C

def certify(B,M):
    n = len(B)
    full = (1<<n)-1
    assert sorted(M)==list(range(n)) and all(B[i]>>M[i]&1 for i in range(n))
    A = [sum(1<<M.index(j) for j in bits(r) if j!=M[i]) for i,r in enumerate(B)]
    rev = transpose(A)
    deg = [(rev[i].bit_count(),A[i].bit_count()) for i in range(n)]
    assert all(min(p)>=3 and p!=(3,3) for p in deg)
    dels = [sum(1<<v for v in x) for t in range(3) for x in it.combinations(range(n),t)]
    def reach(G,i,S):
        q = seen = 1<<i
        while q:
            b = q & -q
            z = G[b.bit_length()-1] & ~(S|seen)
            seen |= z
            q = (q^b)|z
        return seen
    for S in dels:
        i = next(bits(full^S))
        assert reach(A,i,S)==reach(rev,i,S)==(full^S)
    seps = []
    for i,r in enumerate(A):
        for j in bits(r):
            A[i] ^= 1<<j
            S = next(S for S in dels if not S&((1<<i)|(1<<j)) and not reach(A,i,S)&(1<<j))
            seps.append((i,j,tuple(bits(S))))
            A[i] ^= 1<<j
    print("HIT: rows,diagonal,degrees(in,out),strong deletion counts:",B,M,deg,
          [math.comb(n,t) for t in range(3)])
    print("arcs with separators:",seps,flush=True)
    raise SystemExit

def neighborhood(B):
    n = len(B)
    U,pc,need = tables[n]
    N = np.zeros(1<<n,dtype=np.int32)
    for i,r in enumerate(B):
        b = 1<<i
        N[b:b*2] = N[:b]|r
    return N,pc[N]-need

def testcore(B,N,sl,st):
    n = len(B)
    full = (1<<n)-1
    U,pc,need = tables[n]
    C = transpose(B)
    lc = sum(1<<j for j,c in enumerate(C) if c.bit_count()==4)
    allowed = [r & ~lc if r.bit_count()==4 else r for r in B]
    sz,M = matching(allowed)
    d = n-sz
    st['def'][d] += 1
    if d==0:
        certify(B,M)
    take = (sl==0)&(U!=0)&(pc<=n-3)
    T,Nt = U[take],N[take]
    def pack(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    inside = [pack((T & (1<<i))!=0) for i in range(n)]
    absent = [pack((Nt & (1<<i))==0) for i in range(n)]
    W = []
    for i,r in enumerate(B):
        for j in bits(r):
            w = inside[i]
            for a in bits(C[j]^(1<<i)):
                w &= ~inside[a]
            assert w, ("not an inclusion-minimal core",i,j,B)
            W.append((i,j,w))
    adds = [(i,j) for i,r in enumerate(B) for j in bits(full^r)]
    m = len(adds)
    pairs = math.comb(m,2)-sum(math.comb(n-r.bit_count(),2) for r in (*B,*C))
    st['tested'].update({0:1,1:m,2:pairs})
    if d>2:
        return
    live = []
    viable = []
    for h,(a,b) in enumerate(adds):
        L = [w & ~(inside[a] if b==j else (inside[a]&absent[b])) for i,j,w in W]
        live.append(L)
        fixed = [(a,b)]
        ur,uc = 1<<a,1<<b
        for z,(i,j,w) in enumerate(W):
            if L[z]:
                continue
            if ur>>i&1 or uc>>j&1 or not (allowed[i]>>j&1):
                break
            fixed.append((i,j))
            ur |= 1<<i
            uc |= 1<<j
        else:
            viable.append(h)
            if d<=1:
                st['Rpass'][1] += 1
                sz,M = matching(allowed,fixed)
                if sz==n:
                    B1 = list(B)
                    B1[a] |= 1<<b
                    certify(B1,M)
    for h,g in it.combinations(viable,2):
        a,b = adds[h]
        c,f = adds[g]
        if a==c or b==f:
            continue
        fixed = [adds[h],adds[g]]
        ur,uc = (1<<a)|(1<<c),(1<<b)|(1<<f)
        for z,(i,j,w) in enumerate(W):
            if live[h][z]&live[g][z]:
                continue
            if ur>>i&1 or uc>>j&1 or not (allowed[i]>>j&1):
                break
            fixed.append((i,j))
            ur |= 1<<i
            uc |= 1<<j
        else:
            st['Rpass'][2] += 1
            sz,M = matching(allowed,fixed)
            if sz==n:
                B2 = list(B)
                B2[a] |= 1<<b
                B2[c] |= 1<<f
                certify(B2,M)

def generate(n,H,st,limit):
    # r+s=n-2: a core with a matching saturating all high endpoints
    # already attains the exact rank threshold for two additions.
    r = (n-2)//2
    s = n-2-r
    lr,lc = n-r,n-s
    full = (1<<n)-1
    H = set(H)
    pool = IDPool()
    E = [[pool.id() for j in range(n)] for i in range(n)]
    cnf = []
    var = []
    const = {}
    def count(lits,k,kind):
        if not (0<=k<=len(lits)):
            cnf.append([])
        else:
            fn = {'eq':CardEnc.equals,'ge':CardEnc.atleast,'le':CardEnc.atmost}[kind]
            cnf.extend(fn(lits,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i,j in it.product(range(n),repeat=2):
        if (i<r)==(j<s):
            on = ((i,j) in H) if i<r else (i-r==j-s and i-r<5)
            const[i,j] = int(on)
            cnf.append([E[i][j] if on else -E[i][j]])
        else:
            var.append((i,j))
    # For odd n one high row has degree six; its location is not fixed.
    for i in range(n):
        cols = [j for j in range(n) if (i,j) not in const]
        fixed = sum(const.get((i,j),0) for j in range(n))
        count([E[i][j] for j in cols],(5 if i<r else 4)-fixed,
              'ge' if i<r and s!=r else 'eq')
    for j in range(n):
        rows = [i for i in range(n) if (i,j) not in const]
        fixed = sum(const.get((i,j),0) for i in range(n))
        count([E[i][j] for i in rows],(5 if j<s else 4)-fixed,'eq')
    # Break permutations of the five paired low endpoints and of the
    # unpaired low endpoints. First-difference lex comparator.
    def lex(x,y):
        prefix = None
        for a,b in zip(x,y):
            pre = [] if prefix is None else [-prefix]
            cnf.append(pre+[-a,b])
            p = pool.id()
            cnf.append(pre+[a,b,p])
            cnf.append(pre+[-a,-b,p])
            prefix = p
    for i in range(r,n-1):
        if i!=r+4:
            lex(E[i][:s],E[i+1][:s])
    for j in range(s+5,n-1):
        lex([E[i][j] for i in range(r)],[E[i][j+1] for i in range(r)])
    for a,b in sorted(H):
        X,Y = [pool.id() for _ in range(n)],[pool.id() for _ in range(n)]
        cnf.extend([[X[a]],[Y[b]]])
        count(X+Y,n-2,'eq')
        for i,j in it.product(range(n),repeat=2):
            if (i,j)==(a,b):
                continue
            if (i,j) not in const:
                cnf.append([-X[i],-Y[j],-E[i][j]])
            elif const[i,j]:
                cnf.append([-X[i],-Y[j]])
    end = time.monotonic()+limit
    found = 0
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while found<4 and time.monotonic()<end:
            timer = threading.Timer(max(.01,end-time.monotonic()),sol.interrupt)
            timer.start()
            try:
                ans = sol.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sol.clear_interrupt()
            if ans is None:
                break
            if not ans:
                return 'exhausted'
            pos = set(v for v in sol.get_model() if v>0)
            B = tuple(sum(1<<j for j in range(n) if E[i][j] in pos) for i in range(n))
            N,sl = neighborhood(B)
            bad = np.flatnonzero(sl[1:]<0)+1
            if len(bad):
                st['nonexpanding'] += 1
                # Every empty rectangle with nonempty sides of total size
                # n-2 must acquire an edge. Add cuts for this failed model.
                for u0 in bad[:32]:
                    u = int(u0)
                    missing = tuple(bits(full^int(N[u])))
                    # If |U|>n-3, shrink U instead.
                    I = tuple(bits(u))[:n-3]
                    for J in it.islice(it.combinations(missing,n-2-len(I)),12):
                        sol.add_clause([E[i][j] for i in I for j in J])
                continue
            found += 1
            if B not in st['seen']:
                st['seen'].add(B)
                testcore(B,N,sl,st)
                if not st['sample']:
                    st['sample'] = B
            sol.add_clause([-E[i][j] if E[i][j] in pos else E[i][j] for i,j in var])
    return 'sample_limit' if found==4 else 'time_limit'

tables = {}
for n in range(13,17):
    U = np.arange(1<<n,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1<<n)),dtype=np.int8)
    tables[n] = U,pc,np.minimum(n,pc+3)
for n in range(13,17):
    s = (n-1)//2 if n%2 else (n-2)//2
    pp = patterns(s-3)
    random.Random(711+n).shuffle(pp)
    st = {'seen':set(),'tested':Counter(),'def':Counter(),'Rpass':Counter(),
          'nonexpanding':0,'sample':None}
    ends = Counter()
    start = time.monotonic()
    for H in pp:
        remaining = 59-(time.monotonic()-start)
        if remaining<.15:
            break
        ends[generate(n,H,st,min(remaining, 7 if len(pp)<12 else 3))] += 1
    print("n",n,"heavy forest patterns available",len(pp),"SAT outcomes",dict(ends),
          "nonexpanding models separated",st['nonexpanding'],"distinct cores",len(st['seen']),
          "tested by additions",dict(st['tested']),"deficiency",dict(st['def']),
          "passed R and rank screens",dict(st['Rpass']),"first core",st['sample'],flush=True)
```
