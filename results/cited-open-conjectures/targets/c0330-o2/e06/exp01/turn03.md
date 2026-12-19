```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb
import json

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def toggle(N,i,j):
    N[i] ^= 1 << j
    N[j] ^= 1 << i

def templates(d):
    seen = set()
    for z in range(d-1):
        for l in range(d-1-z):
            for r in range(d-1-z-l):
                b = d-2-z-l-r
                for inside in (0,1):
                    ar = [0]*z+[1]*l+[2]*r+[3]*b
                    E = [(i,j) for j,t in enumerate(ar,2) for i in (0,1) if t>>i&1]
                    if inside:
                        E.append((0,1))
                    if len(E)<2:
                        continue
                    N = [0]*d
                    for i,j in E:
                        toggle(N,i,j)
                    if max(x.bit_count() for x in N)>8:
                        continue
                    covers = [(i,j) for i,j in combinations(range(d),2)
                              if all(i in e or j in e for e in E)]
                    def sig(i,j):
                        c = [0]*4
                        for h in range(d):
                            if h!=i and h!=j:
                                c[(N[i]>>h&1)+2*(N[j]>>h&1)] += 1
                        return (N[i]>>j&1,*c)
                    key = min(sig(u,v) for i,j in covers for u,v in ((i,j),(j,i)))
                    if key not in seen:
                        seen.add(key)
                        yield E,N,covers

def cut_multisets(E,N,covers):
    d,f = len(N),len(E)
    c = max(range(d),key=lambda i:N[i].bit_count())
    if N[c].bit_count()!=f:
        if 0 not in N:
            types = {0}
            for i,j in covers:
                types.update((1<<i,1<<j,(1<<i)|(1<<j)))
            yield from combinations_with_replacement(sorted(types),8)
        return
    if f>5:
        return
    C = 1<<c
    leaves = list(bits(N[c]))
    isolates = [i for i in range(d) if i!=c and not N[i]]
    outer = leaves+isolates
    def rec(pos,rem,room,prev,A):
        if pos==len(outer):
            for t in range(1+min(rem,room)):
                for p in range(1+(rem-t if f==2 else 0)):
                    yield tuple(sorted(A+[C]*t+[0]*(rem-t-p)+[N[c]]*p))
            return
        i = outer[pos]
        if pos==len(leaves):
            prev = (0,0)
        limit = min(rem-sum(not N[j] for j in outer[pos+1:]),8-N[i].bit_count())
        for u in range(limit+1):
            for w in range(min(limit-u,room)+1):
                if (u,w)<prev or (not N[i] and not u+w):
                    continue
                yield from rec(pos+1,rem-u-w,room-w,(u,w),
                               A+[1<<i]*u+[C|(1<<i)]*w)
    yield from rec(0,8,8-f,(0,0),[])

def profiles(s):
    d = s+2
    full = (1<<d)-1
    for E,N,covers in templates(d):
        @lru_cache(None)
        def omega(M):
            shared = full
            used = False
            for i,j in E:
                edge = (1<<i)|(1<<j)
                if M&edge==edge:
                    used = True
                    shared &= edge
                    if not shared:
                        return M.bit_count()-2
            return M.bit_count()-int(used)
        demands = []
        for i,j in E:
            ij = (1<<i)|(1<<j)
            M = full & ~(ij|N[i]|N[j])
            if 1+omega(M)<s:
                demands.append((ij,M,s-omega(M)))
        def feasible(A,a,Q,ij,M,lo):
            if comb(lo,2)>Q:
                return False
            eligible = [x for x in A if not x&ij]
            for t in range(lo,min(s,len(eligible))+1):
                cost = comb(t,2)
                if cost>Q:
                    break
                for T in combinations(eligible,t):
                    U, residual = M,a
                    for x in T:
                        U &= ~x
                        residual -= min(t-1,x.bit_count())
                    if t+omega(U)>=s and 2*(Q-cost)>=residual:
                        return True
            return False
        for A in cut_multisets(E,N,covers):
            a = sum(x.bit_count() for x in A)
            Q = len(E)+a-10
            if 2*Q<a:
                continue
            if not all(1<=N[i].bit_count()+sum(x>>i&1 for x in A)<=8 for i in range(d)):
                continue
            if all(feasible(A,a,Q,*item) for item in demands):
                yield E,A,Q

def witness(N,s):
    full = (1<<len(N))-1
    high = sum(1<<i for i,h in enumerate(N) if h.bit_count()>=s+5)
    def path(i,unused,left):
        if not left:
            return (i,)
        for j in bits(unused & N[i]):
            p = path(j,unused^(1<<j),left-1)
            if p is not None:
                return (i,)+p
        return None
    def center(chosen,avail,common,left):
        if common.bit_count()<left+6:
            return None
        if not left:
            for i in bits(common):
                p = path(i,common^(1<<i),5)
                if p is not None:
                    return tuple(bits(chosen)),p
            return None
        while avail.bit_count()>=left:
            b = avail & -avail
            i = b.bit_length()-1
            avail ^= b
            w = center(chosen|b,avail&N[i],common&N[i],left-1)
            if w is not None:
                return w
        return None
    return center(0,high,full,s)

def check(N,s,w,edge):
    C,P = w
    assert len(C)==s and len(P)==6 and len(set(C+P))==s+6
    es = [*combinations(C,2),*((i,j) for i in C for j in P),*zip(P,P[1:])]
    assert all(N[i]>>j&1 for i,j in es)
    assert any((i,j)==edge or (j,i)==edge for i,j in es)

tree = [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(1,10)]
for s0 in (0,4):
    n0 = 11+s0
    N0 = [0]*n0
    for i,j in combinations(range(n0),2):
        if i<s0:
            toggle(N0,i,j)
    for i,j in tree:
        toggle(N0,i+s0,j+s0)
    assert witness(N0,s0) is None
    repaired = 0
    for i,j in combinations(range(n0),2):
        if not (N0[i]>>j&1):
            toggle(N0,i,j)
            check(N0,s0,witness(N0,s0),(i,j))
            toggle(N0,i,j)
            repaired += 1
    print("control",s0,"edges",sum(x.bit_count() for x in N0)//2,"repairs",repaired,flush=True)
    assert repaired==45

choices = [[[(sum(1<<j for j in js),js) for js in combinations(range(i+1,8),t)]
            for t in range(8-i)] for i in range(8)]

@lru_cache(None)
def xgraphs(req,Q):
    R = [0]*8
    out = []
    def visit(i,left):
        if i==8:
            out.append(tuple(R))
            return
        deficit = [max(0,req[j]-R[j].bit_count()) for j in range(i,8)]
        total = sum(deficit)
        if total>2*left or max(deficit)>7-i:
            return
        tight = total==2*left
        lo = deficit[0]
        forbidden = sum(1<<j for j in range(i+1,8) if not deficit[j-i]) if tight else 0
        for t in range(lo,1+(lo if tight else min(left,7-i))):
            for M,js in choices[i][t]:
                if M&forbidden:
                    continue
                R[i] ^= M
                for j in js:
                    R[j] ^= 1<<i
                visit(i+1,left-t)
                for j in js:
                    R[j] ^= 1<<i
                R[i] ^= M
    visit(0,Q)
    return out

@lru_cache(None)
def cycle_components(R):
    if any(m.bit_count()!=2 for m in R):
        return None
    unseen = set(range(8))
    cycles = []
    while unseen:
        u = min(unseen)
        prev = -1
        cyc = []
        while u in unseen:
            unseen.remove(u)
            cyc.append(u)
            w = next(j for j in bits(R[u]) if j!=prev)
            prev,u = u,w
        assert u==cyc[0]
        cycles.append(tuple(cyc))
    return tuple(cycles)

@lru_cache(None)
def necklace(seq):
    return min(t[i:]+t[:i] for t in (seq,seq[::-1]) for i in range(len(t)))

def hosts(s,E,A,Q,st):
    d = s+2
    n = s+11
    off = d+1
    base = [0]*n
    for i,j in combinations(range(d+1),2):
        toggle(base,i,j)
    for i,j in E:
        toggle(base,i,j)
    for x,M in enumerate(A,off):
        for i in bits(((1<<d)-1)^M):
            toggle(base,i,x)
    fixed = ([("D",i,j) for i,j in E]+[("vX",d,x) for x in range(off,n)]
             +[("DX",i,x) for x,M in enumerate(A,off) for i in bits(M)])
    # For 2-regular X, sorted dihedral color necklaces are an exact
    # isomorphism key fixing D pointwise. Keep multiplicities for labelled counts.
    orbits = {}
    mult = Counter()
    for R in xgraphs(tuple(M.bit_count() for M in A),Q):
        cycles = cycle_components(R)
        key = R if cycles is None else tuple(sorted(necklace(tuple(A[i] for i in cyc))
                                                    for cyc in cycles))
        orbits.setdefault(key,R)
        mult[key] += 1
    for key,R in orbits.items():
        wgt = mult[key]
        N = base.copy()
        for i,M in enumerate(R,off):
            N[i] |= M<<off
        q = sum(M.bit_count() for M in R)//2
        e = sum(M.bit_count() for M in N)//2
        B = comb(s,2)+11*s
        assert min(M.bit_count() for M in N)==d
        assert e==B+19-len(E)-sum(M.bit_count() for M in A)+q<B+10
        st["tested"] += 1
        st["tested_labelled"] += wgt
        if witness(N,s) is not None:
            continue
        st["free"] += 1
        st["free_labelled"] += wgt
        missing = fixed+[("XX",off+i,off+j) for i,j in combinations(range(8),2) if not R[i]>>j&1]
        assert len(missing)==comb(n,2)-e
        cert = []
        for kind,i,j in missing:
            toggle(N,i,j)
            w = witness(N,s)
            if w is not None:
                check(N,s,w,(i,j))
            toggle(N,i,j)
            if w is None:
                st["fail_"+kind] += 1
                st["fail_"+kind+"_labelled"] += wgt
                break
            cert.append(((i,j),w))
        else:
            st["saturated"] += 1
            print("COUNTEREXAMPLE",json.dumps({
                "s":s,"k":6,"n":n,"size":e,"rhs":B+10,
                "edges":[(i,j) for i,j in combinations(range(n),2) if N[i]>>j&1],
                "cert":cert}),flush=True)

for s,expected in [(4,18),(5,8),(6,3),(7,1)]:
    rows = list(profiles(s))
    assert len(rows)==expected,(s,len(rows))
    print("s",s,"profile histogram (f,a,Q)",
          sorted(Counter((len(E),sum(x.bit_count() for x in A),Q) for E,A,Q in rows).items()),
          flush=True)
    st = Counter()
    for E,A,Q in rows:
        hosts(s,E,A,Q,st)
    print("s",s,"results",dict(st),flush=True)
```
