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

refs = {
    13:(2322,281,620,1169,5824,5123,1676,278,6210,6432,2276,297,531),
    14:(27,29,39,2074,14496,338,523,284,8388,7488,12032,12293,5792,1760),
    15:(20485,1035,17200,1097,204,1106,325,1286,2115,14976,12802,20880,26672,1188,10792),
    16:(39,86,1065,45,202,270,25232,833,2148,4170,1073,29824,59520,45824,55552,36368)
}

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def tr(B):
    C = [0]*len(B)
    for i,r in enumerate(B):
        for j in bits(r):
            C[j] |= 1<<i
    return C

def neighborhoods(B):
    n = len(B)
    N = np.zeros(1<<n, dtype=np.int32)
    for i,r in enumerate(B):
        b = 1<<i
        N[b:b*2] = N[:b] | r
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

def certificate(B,M):
    n = len(B)
    F = (1<<n)-1
    assert sorted(M)==list(range(n)) and all(B[i]>>M[i]&1 for i in range(n))
    A = [sum(1<<M.index(j) for j in bits(r) if j!=M[i]) for i,r in enumerate(B)]
    rev = tr(A)
    deg = [(rev[i].bit_count(),A[i].bit_count()) for i in range(n)]
    assert all(min(p)>=3 and p!=(3,3) for p in deg)
    dels = [sum(1<<i for i in v) for s in range(3) for v in it.combinations(range(n),s)]
    def reach(G,i,S):
        q = seen = 1<<i
        while q:
            b = q & -q
            z = G[b.bit_length()-1] & ~(S|seen)
            seen |= z
            q = (q^b)|z
        return seen
    for S in dels:
        i = next(bits(F^S))
        assert reach(A,i,S)==reach(rev,i,S)==(F^S)
    seps = []
    for i,r in enumerate(A):
        for j in bits(r):
            A[i] ^= 1<<j
            S = next(S for S in dels if not S&((1<<i)|(1<<j))
                     and not reach(A,i,S)&(1<<j))
            seps.append((i,j,tuple(bits(S))))
            A[i] ^= 1<<j
    print("HIT: augmented rows, matching, (in,out), deletion counts:",B,M,deg,
          [math.comb(n,t) for t in range(3)])
    print("arc list with separators:",seps,flush=True)
    raise SystemExit

def audit(B,N,st):
    n = len(B)
    F = (1<<n)-1
    ids,pc,need = tables[n]
    C = tr(B)
    lc = sum(1<<j for j,c in enumerate(C) if c.bit_count()==4)
    A = [r & ~lc if r.bit_count()==4 else r for r in B]
    M = matching(A)
    d = M.count(-1)
    st['d'][d] += 1
    if not st['best'] or d<st['best'][0]:
        st['best'][:] = [d,B]
    adds = [(i,j) for i,r in enumerate(B) for j in bits(F^r)]
    m = len(adds)
    pairs = math.comb(m,2)-sum(math.comb(n-r.bit_count(),2) for r in (*B,*C))
    st['tested'].update({0:1,1:m,2:pairs})
    tight = (pc[N]==need)&(ids!=0)&(pc<=n-3)
    T,Nt = ids[tight],N[tight]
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
        certificate(B,M)
    if d>2:
        return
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
            if ur>>i&1 or uc>>j&1 or not (A[i]>>j&1):
                return False
            fixed.append((i,j))
            ur |= 1<<i
            uc |= 1<<j
        if d<=len(extra):
            st['Rpass'][len(extra)] += 1
            M = matching(A,fixed)
            if -1 not in M:
                aug = list(B)
                for a,b in extra:
                    aug[a] |= 1<<b
                certificate(aug,M)
        return True
    viable = []
    for h,(a,b) in enumerate(adds):
        live.append([w & ~(inside[a] if b==j else (inside[a]&absent[b])) for i,j,w in W])
        if compatible(h,h):
            viable.append(h)
    for h,g in it.combinations(viable,2):
        a,b = adds[h]
        i,j = adds[g]
        if a!=i and b!=j:
            compatible(h,g)

def template(n,trial,rng,rcuts):
    F = (1<<n)-1
    def interval(a,m):
        return sum(1<<((a+i)%n) for i in range(m))
    def cut(a,m):
        return interval(a,m), F^interval(a,m+3)
    mode = trial%5
    if mode==0:
        return tuple(cut(0,i) for i in range(1,n-2))
    if mode==1:
        steps = sorted(rng.sample(range(1,n-2),rng.randint(2,n-6)))
        return tuple(cut(0,i) for i in steps)
    if mode==2:
        cuts = []
        a,m = rng.randrange(n),1
        while m<=n-4:
            if rng.randrange(3)!=0:
                cuts.append(cut(a,m))
            a -= rng.randrange(2)
            m += 1
        return tuple(cuts)
    if mode==3:
        return tuple(set(cut(rng.randrange(n),rng.randint(2,n-5))
                         for _ in range(rng.randint(3,10))))
    return tuple(rng.sample(rcuts,min(len(rcuts),rng.randint(3,14))))

def solve_template(n,cuts,dmax,st,limit):
    F = (1<<n)-1
    pool = IDPool()
    cnf = []
    def card(V,k,lower,gate=None):
        pre = [] if gate is None else [-gate]
        if (lower and k>len(V)) or (not lower and k<0):
            cnf.append(pre)
        elif (lower and k>0) or (not lower and k<len(V)):
            fun = CardEnc.atleast if lower else CardEnc.atmost
            cnf.extend(pre+c for c in fun(V,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    allow = [F]*n
    for I,J in cuts:
        assert I and J and I.bit_count()+J.bit_count()==n-3
        for i in bits(I):
            allow[i] &= ~J
    E = {(i,j):pool.id() for i,r in enumerate(allow) for j in bits(r)}
    er = [[E[i,j] for j in bits(r)] for i,r in enumerate(allow)]
    ec = [[E[i,j] for i in range(n) if (i,j) in E] for j in range(n)]
    hr,hc = [pool.id() for _ in range(n)],[pool.id() for _ in range(n)]
    for V,h in zip(er+ec,hr+hc):
        card(V,4,True)
        card(V,4,False,-h)
        card(V,5,True,h)
    # Each chosen empty rectangle is tight in any expanding model.
    # A sole neighbor from either shore certifies that edge's criticality.
    sole = {}
    witness = {e:set() for e in E.values()}
    def private(V):
        V = tuple(sorted(V))
        if not V:
            cnf.append([])
            return
        if V not in sole:
            cnf.append(list(V))
            p = pool.id()
            card(V,1,False,p)
            sole[V] = p
        for e in V:
            witness[e].add(sole[V])
    for I,J in cuts:
        for j in bits(F^J):
            private([E[i,j] for i in bits(I) if (i,j) in E])
        for i in bits(F^I):
            private([E[i,j] for j in bits(J) if (i,j) in E])
    claims = [[] for _ in range(n)]
    skip = [pool.id() for _ in range(n)]
    card(skip,dmax,False)
    for i,r in enumerate(allow):
        L = []
        for j in bits(r):
            e = E[i,j]
            cnf.append([-e,-hr[i],-hc[j]]+sorted(witness[e]))
            y = pool.id()
            cnf.extend([[-y,e],[-y,hr[i],hc[j]]])
            claims[j].append(y)
            L.append(y)
        cnf.append([skip[i]]+L)
    for L in claims:
        card(L,1,False)
    card(hr+hc,n-dmax,True)
    _,pc,need = tables[n]
    end = time.monotonic()+limit
    found = 0
    enforced = set()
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
            B = tuple(sum(1<<j for j in bits(r) if E[i,j] in pos) for i,r in enumerate(allow))
            N = neighborhoods(B)
            bad = np.flatnonzero((pc[N]<need)[1:])+1
            if len(bad):
                st['bad'] += 1
                for u0 in bad[:8]:
                    u = int(u0)
                    assert u not in enforced
                    enforced.add(u)
                    I = list(bits(u))
                    V = []
                    for j in range(n):
                        neighbors = [E[i,j] for i in I if (i,j) in E]
                        if neighbors:
                            p = pool.id()
                            sol.add_clause([-p]+neighbors)
                            V.append(p)
                    k = min(n,len(I)+3)
                    if k>len(V):
                        sol.add_clause([])
                    else:
                        for c in CardEnc.atleast(V,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses:
                            sol.add_clause(c)
                continue
            found += 1
            if B not in st['seen']:
                st['seen'].add(B)
                audit(B,N,st)
            sol.add_clause([-e if e in pos else e for e in E.values()])
    return 'sample_limit' if found==4 else 'time_limit'

tables = {}
for n,Bref in refs.items():
    ids = np.arange(1<<n,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1<<n)),dtype=np.int8)
    tables[n] = ids,pc,np.minimum(n,pc+3)
    N = neighborhoods(Bref)
    F = (1<<n)-1
    rcuts = [(int(u),F^int(N[u])) for u in ids[(pc[N]==pc+3)&(pc>=2)&(pc<=n-5)]]
    rng = random.Random(681051+n)
    st = {'seen':set(),'tested':Counter(),'d':Counter(),'Rpass':Counter(),'best':[],'bad':0}
    outcomes = Counter()
    for dmax,budget in [(2,31),(3,15),(4,9)]:
        start = time.monotonic()
        tried = set()
        for trial in range(150):
            left = budget-(time.monotonic()-start)
            if left<.2:
                break
            cuts = tuple(sorted(template(n,trial,rng,rcuts)))
            if cuts in tried:
                continue
            tried.add(cuts)
            result = solve_template(n,cuts,dmax,st,min(left,2.1 if trial==0 else .85))
            outcomes[dmax,result] += 1
    print("n",n,"tight-cut template outcomes (deficiency cap, termination)",dict(outcomes),
          "nonexpanding models",st['bad'],"distinct cores",len(st['seen']),
          "tests by t",dict(st['tested']),"actual deficiency",dict(st['d']),
          "R and rank pass",dict(st['Rpass']),"closest",st['best'],flush=True)
```
