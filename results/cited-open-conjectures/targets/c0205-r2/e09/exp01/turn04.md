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

def transpose(B):
    C = [0]*len(B)
    for i,r in enumerate(B):
        for j in bits(r):
            C[j] |= 1<<i
    return C

def match(A, fixed=()):
    n = len(A)
    owner = [-1]*n
    M = [-1]*n
    lock = 0
    for i,j in fixed:
        assert M[i]<0 and owner[j]<0
        owner[j], M[i] = i,j
        lock |= 1<<j
    def push(i):
        nonlocal seen
        q = A[i] & ~seen
        while q:
            b = q & -q
            q ^= b
            if seen & b:
                continue
            seen |= b
            j = b.bit_length()-1
            if owner[j]<0 or push(owner[j]):
                owner[j], M[i] = i,j
                return True
        return False
    for i in range(n):
        if M[i]<0:
            seen = lock
            push(i)
    return M

def certificate(B,M):
    n = len(B)
    full = (1<<n)-1
    assert sorted(M)==list(range(n)) and all(B[i]>>M[i]&1 for i in range(n))
    A = [sum(1<<M.index(j) for j in bits(r) if j!=M[i]) for i,r in enumerate(B)]
    rev = transpose(A)
    deg = [(rev[i].bit_count(),A[i].bit_count()) for i in range(n)]
    assert all(min(p)>=3 and p!=(3,3) for p in deg)
    dels = [sum(1<<i for i in s) for t in range(3) for s in it.combinations(range(n),t)]
    def reach(G,i,S):
        q = seen = 1<<i
        while q:
            b = q & -q
            new = G[b.bit_length()-1] & ~(seen|S)
            seen |= new
            q = (q^b)|new
        return seen
    for S in dels:
        i = next(bits(full^S))
        assert reach(A,i,S)==reach(rev,i,S)==(full^S)
    witnesses = []
    for i,r in enumerate(A):
        for j in bits(r):
            A[i] ^= 1<<j
            S = next(S for S in dels if not S&((1<<i)|(1<<j)) and not reach(A,i,S)&(1<<j))
            witnesses.append((i,j,tuple(bits(S))))
            A[i] ^= 1<<j
    print("HIT: rows,diagonal,degree(in,out),strong deletion counts:",B,M,deg,
          [math.comb(n,t) for t in range(3)])
    print("arc list with separators:",witnesses,flush=True)
    raise SystemExit

def neighborhoods(B):
    n = len(B)
    U,pc,need = tables[n]
    N = np.zeros(1<<n,dtype=np.int32)
    for i,r in enumerate(B):
        b = 1<<i
        N[b:b*2] = N[:b]|r
    return N,pc[N]-need

def test(B,N,sl,st):
    n = len(B)
    full = (1<<n)-1
    U,pc,need = tables[n]
    C = transpose(B)
    lc = sum(1<<j for j,c in enumerate(C) if c.bit_count()==4)
    A = [r & ~lc if r.bit_count()==4 else r for r in B]
    M = match(A)
    d = M.count(-1)
    st['def'][d] += 1
    T = (U!=0)&(pc<=n-3)&(sl==0)
    T,Nt = U[T],N[T]
    def pack(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    inside = [pack((T & (1<<i))!=0) for i in range(n)]
    absent = [pack((Nt & (1<<j))==0) for j in range(n)]
    W = []
    for i,r in enumerate(B):
        for j in bits(r):
            w = inside[i]
            for a in bits(C[j]^(1<<i)):
                w &= ~inside[a]
            assert w, ("nonminimal core",B,i,j)
            W.append((i,j,w))
    adds = [(i,j) for i,r in enumerate(B) for j in bits(full^r)]
    m = len(adds)
    pairs = math.comb(m,2)-sum(math.comb(n-r.bit_count(),2) for r in (*B,*C))
    st['tested'].update({0:1,1:m,2:pairs})
    if d==0:
        certificate(B,M)
    if d>2:
        return
    live = []
    def compatible(hs):
        extra = [adds[h] for h in hs]
        ur = sum(1<<i for i,j in extra)
        uc = sum(1<<j for i,j in extra)
        fixed = extra[:]
        L,K = live[hs[0]],live[hs[-1]]
        for z,(i,j,w) in enumerate(W):
            if L[z]&K[z]:
                continue
            if ur>>i&1 or uc>>j&1 or not (A[i]>>j&1):
                return False
            ur |= 1<<i
            uc |= 1<<j
            fixed.append((i,j))
        if len(hs)>=d:
            st['Rpass'][len(hs)] += 1
            M = match(A,fixed)
            if -1 not in M:
                aug = list(B)
                for i,j in extra:
                    aug[i] |= 1<<j
                certificate(aug,M)
        return True
    viable = []
    for h,(a,b) in enumerate(adds):
        live.append([w & ~(inside[a] if b==j else inside[a]&absent[b]) for i,j,w in W])
        if compatible((h,)):
            viable.append(h)
    for h,g in it.combinations(viable,2):
        i,j = adds[h]
        a,b = adds[g]
        if i!=a and j!=b:
            compatible((h,g))

def forests(q):
    def part(a):
        if len(a)==q:
            yield a
        else:
            for c in range(max(a,default=-1)+2):
                yield from part(a+(c,))
    def norm(a):
        d = {}
        return tuple(d.setdefault(v,len(d)) for v in a)
    perms = list(it.permutations(range(q)))
    orbit = {a:[norm(a[i] for i in p) for p in perms] for a in part(())}
    ans = []
    for a,pa in orbit.items():
        for b,pb in orbit.items():
            E = tuple(zip(a,b))
            if len(set(E))<q or min(zip(pa,pb))!=(a,b):
                continue
            parent = {}
            def find(x):
                while x in parent:
                    x = parent[x]
                return x
            for i,j in E:
                u,v = find(i),find(~j)
                if u==v:
                    break
                parent[u] = v
            else:
                ans.append(E)
    return ans

def search(n,F,H,st,limit):
    r = (n-2)//2
    s = n-2-r
    F,H = set(F),set(H)
    pool = IDPool()
    E = [[pool.id() for j in range(n)] for i in range(n)]
    cnf = []
    const = {}
    free = []
    def card(lits,bound,kind):
        if (kind!='le' and bound>len(lits)) or (kind!='ge' and bound<0):
            cnf.append([])
        elif (kind=='ge' and bound<=0) or (kind=='le' and bound>=len(lits)):
            pass
        elif bound==0:
            cnf.extend([[-v] for v in lits])
        elif bound==len(lits):
            cnf.extend([[v] for v in lits])
        else:
            fn = {'eq':CardEnc.equals,'ge':CardEnc.atleast,'le':CardEnc.atmost}[kind]
            cnf.extend(fn(lits,bound=bound,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i,j in it.product(range(n),repeat=2):
        if (i<r)==(j<s):
            val = ((i,j) in H) if i<r else ((i-r,j-s) in F)
            const[i,j] = int(val)
            cnf.append([E[i][j] if val else -E[i][j]])
        else:
            free.append((i,j))
    for i in range(n):
        card([E[i][j] for j in range(n) if (i,j) not in const],
             (5 if i<r else 4)-sum(const.get((i,j),0) for j in range(n)),
             'ge' if i<r and s!=r else 'eq')
    for j in range(n):
        card([E[i][j] for i in range(n) if (i,j) not in const],
             (5 if j<s else 4)-sum(const.get((i,j),0) for i in range(n)), 'eq')
    def lex(x,y):
        pre = []
        for a,b in zip(x,y):
            cnf.append(pre+[-a,b])
            p = pool.id()
            cnf.append(pre+[a,b,p])
            cnf.append(pre+[-a,-b,p])
            pre = [-p]
    def groups(objects,key,word):
        gg = {}
        for v in objects:
            gg.setdefault(key(v),[]).append(v)
        for group in gg.values():
            for a,b in zip(group,group[1:]):
                lex(word(a),word(b))
    # Minimize the low-row/high-column block lexicographically first,
    # then the high-row/low-column block. Isolated K2 components of F
    # permit paired row/column permutations; order them on the first block.
    groups(range(s),lambda j: tuple(i for i in range(r) if (i,j) in H),
           lambda j:[E[i][j] for i in range(r,n)])
    groups(range(r),lambda i: tuple(j for j in range(s) if (i,j) in H),
           lambda i:E[i][s:])
    fr = {i:tuple(j for j in range(n-s) if (i,j) in F) for i in range(n-r)}
    fc = {j:tuple(i for i in range(n-r) if (i,j) in F) for j in range(n-s)}
    groups(range(n-r), lambda i: ('pair',) if len(fr[i])==1 and len(fc[fr[i][0]])==1
           else ('row',fr[i]), lambda i:E[r+i][:s])
    groups(range(n-s),lambda j:fc[j],lambda j:[E[i][s+j] for i in range(r)])
    for a,b in sorted(H):
        X,Y = [pool.id() for _ in range(n)],[pool.id() for _ in range(n)]
        cnf.extend([[X[a]],[Y[b]]])
        card(X+Y,n-2,'eq')
        for i,j in it.product(range(n),repeat=2):
            if (i,j)==(a,b):
                continue
            if (i,j) not in const:
                cnf.append([-X[i],-Y[j],-E[i][j]])
            elif const[i,j]:
                cnf.append([-X[i],-Y[j]])
    end = time.monotonic()+limit
    found = 0
    enforced = set()
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while found<3 and time.monotonic()<end:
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
            pos = {v for v in sol.get_model() if v>0}
            B = tuple(sum(1<<j for j,v in enumerate(row) if v in pos) for row in E)
            N,sl = neighborhoods(B)
            bad = np.flatnonzero(sl[1:]<0)+1
            if len(bad):
                st['bad'] += 1
                for u0 in bad[:16]:
                    u = int(u0)
                    assert u not in enforced
                    enforced.add(u)
                    I = list(bits(u))
                    lits = []
                    fixed = 0
                    for j in range(n):
                        if any(const.get((i,j))==1 for i in I):
                            fixed += 1
                        else:
                            V = [E[i][j] for i in I if (i,j) not in const]
                            if V:
                                v = pool.id()
                                sol.add_clause([-v]+V)
                                lits.append(v)
                    t = min(n,len(I)+3)-fixed
                    if t>len(lits):
                        sol.add_clause([])
                    elif t>0:
                        for c in CardEnc.atleast(lits,bound=t,vpool=pool,
                                                 encoding=EncType.seqcounter).clauses:
                            sol.add_clause(c)
                continue
            found += 1
            if B not in st['seen']:
                st['seen'].add(B)
                test(B,N,sl,st)
                if not st['sample']:
                    st['sample'] = B
            sol.add_clause([-E[i][j] if E[i][j] in pos else E[i][j] for i,j in free])
    return 'sample_limit' if found==3 else 'time_limit'

tables = {}
for n in range(13,17):
    U = np.arange(1<<n,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1<<n)),dtype=np.int8)
    tables[n] = U,pc,np.minimum(n,pc+3)
ff = {q:forests(q) for q in (4,5)}
base = tuple((i,i) for i in range(5))
for n,f,seconds in [(16,5,75),(13,6,42),(14,6,42),(15,6,42),(16,6,42)]:
    s = n-2-(n-2)//2
    Fs = [base] if f==5 else [base+(e,) for e in ((5,5),(5,0),(0,5),(0,1))]
    cases = list(it.product(range(len(Fs)),range(len(ff[s-8+f]))))
    random.Random(901*n+f).shuffle(cases)
    st = {'seen':set(),'tested':Counter(),'def':Counter(),'Rpass':Counter(),'bad':0,'sample':None}
    ends = Counter()
    unfinished = []
    start = time.monotonic()
    for fi,hi in cases:
        remaining = seconds-(time.monotonic()-start)
        if remaining<.15:
            break
        H = ff[s-8+f][hi]
        outcome = search(n,Fs[fi],H,st,min(remaining,12 if f==5 else 1.8))
        ends[outcome] += 1
        if outcome!='exhausted':
            unfinished.append((fi,hi))
    print("n,f",n,f,"forest classes",len(ff[s-8+f]),"cases",len(cases),
          "outcomes",dict(ends),"nonexpanding models",st['bad'],"cores",len(st['seen']),
          "tests t=0,1,2",dict(st['tested']),"deficiencies",dict(st['def']),
          "R and rank pass",dict(st['Rpass']),"sample",st['sample'],
          "unfinished case IDs",unfinished if f==5 else len(unfinished),flush=True)
```
