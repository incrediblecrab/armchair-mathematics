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

def unions(B):
    N = np.zeros(1<<len(B),dtype=np.int32)
    for i,r in enumerate(B):
        b = 1<<i
        N[b:2*b] = N[:b] | r
    return N

def matching(A,fixed=()):
    n = len(A)
    owner,M = [-1]*n,[-1]*n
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
            v = G[b.bit_length()-1] & ~(S|seen)
            seen |= v
            q = (q^b)|v
        return seen
    for S in dels:
        i = next(bits(full^S))
        assert reach(A,i,S)==reach(rev,i,S)==(full^S)
    seps = []
    for i,r in enumerate(A):
        for j in bits(r):
            A[i] ^= 1<<j
            S = next(S for S in dels if not S&((1<<i)|(1<<j))
                     and not reach(A,i,S)&(1<<j))
            seps.append((i,j,tuple(bits(S))))
            A[i] ^= 1<<j
    print("HIT augmented rows, matching, (in,out), strong deletion counts:",
          B,M,deg,[math.comb(n,t) for t in range(3)])
    print("arc list with separators:",seps,flush=True)
    raise SystemExit

def audit(B,N,expected,st):
    n = len(B)
    full = (1<<n)-1
    ids,pc,need = tables[n]
    C = transpose(B)
    lc = sum(1<<j for j,c in enumerate(C) if c.bit_count()==4)
    A = [r & ~lc if r.bit_count()==4 else r for r in B]
    M = matching(A)
    d = M.count(-1)
    assert d==expected
    st['def'][d] += 1
    adds = [(i,j) for i,r in enumerate(B) for j in bits(full^r)]
    m = len(adds)
    pairs = math.comb(m,2)-sum(math.comb(n-r.bit_count(),2) for r in (*B,*C))
    st['tested'].update({0:1,1:m,2:pairs})
    take = (pc[N]==need)&(ids!=0)&(pc<=n-3)
    T,Nt = ids[take],N[take]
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
            assert w, ("core not minimal",B,i,j)
            W.append((i,j,w))
    if d==0:
        certify(B,M)
    if d>2:
        return
    live = []
    def compatible(h,g):
        extra = [adds[h]] if h==g else [adds[h],adds[g]]
        ur = sum(1<<i for i,j in extra)
        uc = sum(1<<j for i,j in extra)
        fixed = extra[:]
        L,K = live[h],live[g]
        for z,(i,j,w) in enumerate(W):
            if L[z]&K[z]:
                continue
            if ur>>i&1 or uc>>j&1 or not (A[i]>>j&1):
                return False
            ur |= 1<<i
            uc |= 1<<j
            fixed.append((i,j))
        if d<=len(extra):
            st['Rpass'][len(extra)] += 1
            M = matching(A,fixed)
            if -1 not in M:
                aug = list(B)
                for a,b in extra:
                    aug[a] |= 1<<b
                certify(aug,M)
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

def search(n,H,st,limit):
    # Core = a bipartite 4-factor plus the high-high matching (i,i+3).
    # In the factor, [0,i] x [i+3,n-1] is empty for each selected i.
    # These only-crossing rectangles certify all high-high edges.
    full = (1<<n)-1
    H = set(H)
    hc = {i+3 for i in H}
    allow = [full]*n
    for i in H:
        for a in range(i+1):
            allow[a] &= (1<<(i+3))-1
        for b in hc:
            allow[i] &= ~(1<<b)
    C = transpose(allow)
    if min(r.bit_count() for r in allow+C)<4:
        return 'degree_infeasible'
    pool = IDPool()
    E = {(i,j):pool.id() for i,r in enumerate(allow) for j in bits(r)}
    cnf = []
    def card(V,k,mode):
        if mode=='le' and k>=len(V):
            return
        if mode=='eq' and k==len(V):
            cnf.extend([[v] for v in V])
            return
        f = CardEnc.equals if mode=='eq' else CardEnc.atmost
        cnf.extend(f(V,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i,r in enumerate(allow):
        card([E[i,j] for j in bits(r)],4,'eq')
    for j,c in enumerate(C):
        card([E[i,j] for i in bits(c)],4,'eq')
    d = n-2*len(H)
    # There are exactly 4d low-low edges. Expansion implies their
    # matching number is at least d+3 (the empty-rectangle bound).
    if d==1:
        for i in range(n):
            if i not in H:
                card([E[i,j] for j in bits(allow[i]) if j not in hc],1,'le')
        for j in range(n):
            if j not in hc:
                card([E[i,j] for i in bits(C[j]) if i not in H],1,'le')
    def lex(x,y):
        pre = []
        for a,b in zip(x,y):
            cnf.append(pre+[-a,b])
            p = pool.id()
            cnf.append(pre+[a,b,p])
            cnf.append(pre+[-a,-b,p])
            pre = [-p]
    for v in set(allow[i] for i in range(n) if i not in H):
        group = [i for i in range(n) if i not in H and allow[i]==v]
        for i,a in zip(group,group[1:]):
            lex([E[i,j] for j in bits(v)],[E[a,j] for j in bits(v)])
    for v in set(C[j] for j in range(n) if j not in hc):
        group = [j for j in range(n) if j not in hc and C[j]==v]
        for j,b in zip(group,group[1:]):
            lex([E[i,j] for i in bits(v)],[E[i,b] for i in bits(v)])
    ids,pc,need = tables[n]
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
            pos = {v for v in sol.get_model() if v>0}
            B = tuple(sum(1<<j for j in bits(r) if E[i,j] in pos)
                      | ((1<<(i+3)) if i in H else 0) for i,r in enumerate(allow))
            N = unions(B)
            bad = ids[(ids!=0)&(pc[N]<need)]
            if len(bad):
                st['nonexp'] += 1
                clauses = set()
                for u0 in bad[:32]:
                    u = int(u0)
                    I = tuple(bits(u))[:n-3]
                    J = tuple(bits(full^int(N[u])))
                    for cols in it.islice(it.combinations(J,n-2-len(I)),12):
                        assert not any(i in H and i+3 in cols for i in I)
                        clauses.add(tuple(E[i,j] for i in I for j in cols if (i,j) in E))
                assert clauses
                for cl in clauses:
                    sol.add_clause(list(cl))
                continue
            found += 1
            if B not in st['seen']:
                st['seen'].add(B)
                audit(B,N,d,st)
                if d not in st['example']:
                    st['example'][d] = B
            sol.add_clause([-e if e in pos else e for e in E.values()])
    return 'sample_limit' if found==4 else 'time_limit'

tables = {}
for n in range(13,17):
    ids = np.arange(1<<n,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1<<n)),dtype=np.int8)
    tables[n] = ids,pc,np.minimum(n,pc+3)
    st = {'def':Counter(),'tested':Counter(),'Rpass':Counter(),'nonexp':0,'seen':set(),'example':{}}
    rng = random.Random(39173+n)
    for d,budget in [(1 if n%2 else 2,42),(3 if n%2 else 4,13)]:
        r = (n-d)//2
        cases = [H for H in it.combinations(range(1,n-4),r)
                 if H<=tuple(n-4-i for i in reversed(H))]
        rng.shuffle(cases)
        outcomes = Counter()
        start = time.monotonic()
        for H in cases:
            left = budget-(time.monotonic()-start)
            if left<.1:
                break
            outcomes[search(n,H,st,min(left,1.3))] += 1
        print("n,d",n,d,"chain placements up to reflection",len(cases),
              "termination",dict(outcomes),flush=True)
    print("n",n,"nonexpanding factors separated",st['nonexp'],"distinct cores",len(st['seen']),
          "core deficiencies",dict(st['def']),"tests by t",dict(st['tested']),
          "passed R and rank screens",dict(st['Rpass']),"samples",st['example'],flush=True)
```
