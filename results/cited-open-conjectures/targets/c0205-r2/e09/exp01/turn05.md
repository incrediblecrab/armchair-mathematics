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

def tr(B,n):
    C = [0]*n
    for i,r in enumerate(B):
        for j in bits(r):
            C[j] |= 1<<i
    return C

def shell(t,mode,rng):
    # t degree-four vertices on t+3 neighbors. The newest neighbor
    # is private relative to earlier rows, certifying +3 expansion.
    B = [15]
    for i in range(1,t):
        if mode==0:
            s = (0,1,2)
        elif mode==1:
            s = (i,i+1,i+2)
        elif mode==2:
            s = (0,i+1,i+2)
        elif mode==3:
            s = (0,1,i+2)
        elif mode==4:
            s = rng.sample(tuple(bits(rng.choice(B))),3)
        elif mode==5:
            s = rng.sample(range(i+3),3)
        else:
            cnt = tr(B,i+3)
            s = sorted(range(i+3),key=lambda j:(cnt[j].bit_count(),rng.random()))[:3]
        B.append(sum(1<<j for j in s) | (1<<(i+3)))
    return tuple(B)

def profiles(P):
    m = len(P)+3
    inc = tr(P,m)
    best = [-100]*(1<<m)
    N = [0]*(1<<m)
    out = []
    for I in range(1,1<<m):
        b = I & -I
        N[I] = N[I^b] | inc[b.bit_length()-1]
        delta = I.bit_count()-N[I].bit_count()
        prev = max(best[I^(1<<v)] for v in bits(I))
        best[I] = max(delta,prev)
        if delta>prev:
            out.append((I,delta,prev))
    return out

def match(A,fixed=()):
    n = len(A)
    owner = [-1]*n
    M = [-1]*n
    lock = 0
    for i,j in fixed:
        assert M[i]<0 and owner[j]<0
        owner[j],M[i] = i,j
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
                owner[j],M[i] = i,j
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
    rev = tr(A,n)
    deg = [(rev[i].bit_count(),A[i].bit_count()) for i in range(n)]
    assert all(min(p)>=3 and p!=(3,3) for p in deg)
    dels = [sum(1<<v for v in T) for s in range(3) for T in it.combinations(range(n),s)]
    def reach(G,i,S):
        q = seen = 1<<i
        while q:
            b = q & -q
            a = G[b.bit_length()-1] & ~(S|seen)
            seen |= a
            q = (q^b)|a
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
    print("HIT rows, diagonal, degree(in,out), strong deletion counts:",
          B,M,deg,[math.comb(n,s) for s in range(3)])
    print("arc list with separators:",seps,flush=True)
    raise SystemExit

def test(B,st):
    n = len(B)
    F = (1<<n)-1
    C = tr(B,n)
    lc = sum(1<<j for j,c in enumerate(C) if c.bit_count()==4)
    A = [r & ~lc if r.bit_count()==4 else r for r in B]
    M = match(A)
    d = M.count(-1)
    assert d<=2
    st['def'][d] += 1
    U,pc = tabs[n]
    N = np.zeros(1<<n,dtype=np.int32)
    for i,r in enumerate(B):
        b = 1<<i
        N[b:b*2] = N[:b]|r
    slack = pc[N]-np.minimum(n,pc+3)
    assert min(slack[1:])>=0
    sel = (slack==0)&(U!=0)&(pc<=n-3)
    T,Nt = U[sel],N[sel]
    def pack(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    inside = [pack((T&(1<<i))!=0) for i in range(n)]
    absent = [pack((Nt&(1<<j))==0) for j in range(n)]
    W = []
    for i,r in enumerate(B):
        for j in bits(r):
            w = inside[i]
            for a in bits(C[j]^(1<<i)):
                w &= ~inside[a]
            assert w
            W.append((i,j,w))
    if d==0:
        certificate(B,M)
    adds = [(a,b) for a,r in enumerate(B) for b in bits(F^r)]
    m = len(adds)
    pairs = math.comb(m,2)-sum(math.comb(n-r.bit_count(),2) for r in (*B,*C))
    st['tested'].update({0:1,1:m,2:pairs})
    live = []
    def compatible(h,g):
        extra = [adds[h]] if h==g else [adds[h],adds[g]]
        ur = sum(1<<a for a,b in extra)
        uc = sum(1<<b for a,b in extra)
        fixed = extra[:]
        L,K = live[h],live[g]
        for z,(i,j,w) in enumerate(W):
            if L[z]&K[z]:
                continue
            if ur>>i&1 or uc>>j&1 or not A[i]>>j&1:
                return False
            ur |= 1<<i
            uc |= 1<<j
            fixed.append((i,j))
        if len(extra)>=d:
            st['Rpass'][len(extra)] += 1
            M = match(A,fixed)
            if -1 not in M:
                aug = list(B)
                for a,b in extra:
                    aug[a] |= 1<<b
                certificate(aug,M)
        return True
    viable = []
    for h,(a,b) in enumerate(adds):
        live.append([w & ~(inside[a] if b==j else inside[a]&absent[b]) for i,j,w in W])
        if compatible(h,h):
            viable.append(h)
    for h,g in it.combinations(viable,2):
        a,b = adds[h]
        i,j = adds[g]
        if a!=i and b!=j:
            compatible(h,g)

def search(P,Q,st,limit):
    # B = [[P,0],[Z,transpose(Q)]]. Only Z is variable.
    t,x = len(P),len(Q)
    n,w,c = t+x+3,x+3,t+3
    pool = IDPool()
    Z = [[pool.id() for j in range(c)] for i in range(w)]
    cnf = []
    def card(V,k,lower,gate=None):
        pre = [] if gate is None else [-gate]
        if lower and k>len(V) or not lower and k<0:
            cnf.append(pre)
        elif lower and k>0 or not lower and k<len(V):
            enc = CardEnc.atleast if lower else CardEnc.atmost
            cnf.extend(pre+cl for cl in enc(V,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    watch = {e:[] for row in Z for e in row}
    cols = profiles(P)
    for I,a,old_a in profiles(Q):
        for J,b,old_b in cols:
            if a+b<=0 or old_a+b>0 or a+old_b>0:
                continue
            # This minimal forbidden empty rectangle must be hit. A
            # selected bridge edge needs a rectangle in which it alone hits.
            cells = [Z[i][j] for i in bits(I) for j in bits(J)]
            cnf.append(cells)
            sole = pool.id()
            card(cells,1,False,sole)
            for e in cells:
                watch[e].append(sole)
    for e,L in watch.items():
        cnf.append([-e]+L)
    cp,cq = tr(P,c),tr(Q,w)
    hr,hc = [pool.id() for _ in range(w)],[pool.id() for _ in range(c)]
    for i in range(w):
        card(Z[i],5-cq[i].bit_count(),True,hr[i])
    for j in range(c):
        card([Z[i][j] for i in range(w)],5-cp[j].bit_count(),True,hc[j])
    card([-h for h in hr+hc],5,False)
    # A size >= n-2 matching avoiding low-low edges, with at most
    # two skipped rows. Non-skipped rows need distinct column owners.
    claims = [[] for _ in range(n)]
    skip = [pool.id() for _ in range(n)]
    card(skip,2,False)
    for i in range(n):
        L = []
        allowed = P[i] if i<t else (1<<c)-1 | (cq[i-t]<<c)
        for j in bits(allowed):
            y = pool.id()
            L.append(y)
            claims[j].append(y)
            high = ([] if i<t else [hr[i-t]])+([] if j>=c else [hc[j]])
            cnf.append([-y]+high)
            if i>=t and j<c:
                cnf.append([-y,Z[i-t][j]])
        cnf.append([skip[i]]+L)
    for L in claims:
        card(L,1,False)
    def lex(A,B):
        pre = []
        for a,b in zip(A,B):
            cnf.append(pre+[-a,b])
            p = pool.id()
            cnf.append(pre+[a,b,p])
            cnf.append(pre+[-a,-b,p])
            pre = [-p]
    def syms(S,word):
        def interchangeable(i,j):
            togg = (1<<i)|(1<<j)
            return sorted(r^togg if (r>>i^r>>j)&1 else r for r in S)==sorted(S)
        groups = []
        for v in range(len(S)+3):
            gr = next((g for g in groups if interchangeable(v,g[-1])),None)
            if gr is None:
                groups.append([v])
            else:
                lex(word(gr[-1]),word(v))
                gr.append(v)
    syms(Q,lambda i:Z[i])
    syms(P,lambda j:[Z[i][j] for i in range(w)])
    end = time.monotonic()+limit
    found = 0
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while found<5 and time.monotonic()<end:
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
            B = P+tuple((cq[i]<<c)|sum(1<<j for j in range(c) if Z[i][j] in pos)
                        for i in range(w))
            found += 1
            if B not in st['seen']:
                st['seen'].add(B)
                test(B,st)
                if st['example'] is None:
                    st['example'] = B
            sol.add_clause([-e if e in pos else e for row in Z for e in row])
    return 'sample_limit' if found==5 else 'time_limit'

tabs = {}
for n in range(13,17):
    tabs[n] = (np.arange(1<<n,dtype=np.int32),
               np.fromiter((i.bit_count() for i in range(1<<n)),dtype=np.int8))
    rng = random.Random(420903+n)
    st = {'seen':set(),'tested':Counter(),'def':Counter(),'Rpass':Counter(),'example':None}
    ends = Counter()
    seen = set()
    jobs = list(it.product(range(2,(n-3)//2+1),range(7),range(7)))
    rng.shuffle(jobs)
    start = time.monotonic()
    for t,i,j in jobs:
        left = 57-(time.monotonic()-start)
        if left<.25:
            break
        P,Q = shell(t,i,rng),shell(n-3-t,j,rng)
        if (P,Q) in seen or (Q,P) in seen:
            continue
        seen.add((P,Q))
        ends[search(P,Q,st,min(1.7,left))] += 1
    print("n",n,"tight-block shell pairs",len(seen),"rank>=n-2 core SAT outcomes",dict(ends),
          "distinct qualifying cores",len(st['seen']),"deficiencies",dict(st['def']),
          "tested by additions",dict(st['tested']),"passed forced-edge and rank screens",
          dict(st['Rpass']),"example",st['example'],flush=True)
```
