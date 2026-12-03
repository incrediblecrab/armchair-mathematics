```python
from itertools import combinations
from functools import cache
from hashlib import sha256
from math import prod
from pysat.solvers import Solver

# Extend the previous witness search to ALL connected simple cubic graphs
# of order 26 without a perfect matching, not just three lobes at one hub.
#
# Choose S maximizing odd(G-S)-|S|, then maximizing |S|. Every odd
# component H is factor-critical: if H-v has a Tutte obstruction X,
# adding X and v to S preserves or increases the deficiency. At least
# three odd components have boundary 1, since 3q-2b <= 3|S| and
# q >= |S|+2. Choose three such lobes. They have odd orders >=5, so
# the connected remaining core has odd order n<=11 and three port stubs.
#
# Close the core by joining its ports to a new vertex h, allowing
# parallel edges. This loopless cubic closure has a perfect matching:
# otherwise the same boundary count demands three disjoint one-boundary
# odd components. Each needs >=5 vertices, except that a component
# containing a parallel pair might use 3. Parallel pairs all meet h,
# so at most one exception is possible. Including the nonempty Tutte
# set needs >=3+5+5+1=14 vertices; the closure has <=12.
#
# Remove h from its complementary 2-factor: a distinguished path
# (possibly a singleton) and cycles of length >=3 remain. The closure
# matching leaves one vertex t unmatched in the core. Conversely pair
# all chord incidences except t, and put stubs at t and both path ends.
# Together with the three lobe matchings and the bridge at t this gives
# exactly the specified 12 structural pairs and two nonadjacent exposed
# vertices. The coloring SAT decision does NOT prescribe their colors.

def partitions(n,lo=3):
    if n==0:
        yield ()
    for k in range(lo,n+1):
        for p in partitions(n-k,k):
            yield (k,)+p

def lobe(n,o):
    h=(n-1)//2
    return [(o+i,o+(i+1)%n) for i in range(n)]+[
        (o+i,o+i+h) for i in range(1,h+1)]

def whole(n,F,q,ports):
    a,b,c=5,5,16-n
    E=F+q+lobe(a,n)+lobe(b,n+a)+lobe(c,n+a+b)
    E += list(zip(ports,(n,n+a,n+a+b)))
    assert len(E)==39 and len({tuple(sorted(e)) for e in E})==39
    I=[set() for _ in range(26)]
    for k,(u,v) in enumerate(E):
        I[u].add(k); I[v].add(k)
    assert all(len(s)==3 for s in I)
    N=[(I[u]|I[v])-{k} for k,(u,v) in enumerate(E)]
    def x(i,j): return i*6+j+1
    with Solver(name='g4') as s:
        for i in range(39):
            xs=[x(i,c) for c in range(6)]
            s.add_clause(xs)
            for u,v in combinations(xs,2): s.add_clause([-u,-v])
            for j in N[i].union(*(N[h] for h in N[i])):
                if j<i:
                    for c in range(0 if j in N[i] else 2,6):
                        s.add_clause([-x(i,c),-x(j,c)])
        if not s.solve():
            raise RuntimeError(("unrestricted UNSAT, needs checked proof",E))
        # A core with an ordinary incidence at each port can accept either
        # of the preceding run's lobe signatures, up to palette permutation.
        for u in sorted(set(ports)):
            s.add_clause([x(i,c) for i in I[u] for c in (0,1)])
        pref=s.solve(assumptions=[x(i,0) for i in range(len(F),len(F)+len(q))]
                     +[x(36,0)])
        if not pref and not s.solve():
            raise RuntimeError(("clean core failed, whole graph SAT",E))
        pos=set(s.get_model())
        C=[next(c for c in range(6) if x(i,c) in pos) for i in range(39)]
    for i,j in combinations(range(39),2):
        if C[i]==C[j]:
            assert j not in N[i] and (C[i]<2 or not (N[i]&N[j]))
    labels={}
    for (u,v),c in zip(q,C[len(F):]):
        labels[u]=labels[v]=c
    return tuple(C[:len(F)] + C[-3:] +
                 [labels[i] for i in range(n) if i!=ports[0]]),pref

def face(n,p,parts,t):
    ports=(t,0,p-1)
    F=[(i,i+1) for i in range(p-1)]
    comp=[0]*p
    o=p
    for h,k in enumerate(parts,1):
        F += [(o+i,o+(i+1)%k) for i in range(k)]
        comp += [h]*k
        o+=k
    assert o==n
    active=tuple(i for i in range(n) if i!=t)
    used={tuple(sorted(e)) for e in F}
    P=[e for e in combinations(active,2) if e not in used]
    ix={e:i for i,e in enumerate(P)}
    def pair(rest,reverse=False):
        if not rest:
            yield 0
            return
        u,*r=rest
        for k,v in enumerate(r):
            e=(v,u) if reverse else (u,v)
            if e in ix:
                for q in pair(r[:k]+r[k+1:],reverse):
                    yield q|(1<<ix[e])
    cuts=[]
    for a in range(1,1<<(len(parts)+1),2):
        if a==(1<<(len(parts)+1))-1: continue
        cuts.append(sum(1<<j for j,(u,v) in enumerate(P)
                        if ((a>>comp[u])^(a>>comp[v]))&1))
    live=[q for q in pair(active) if all(q&cut for cut in cuts)]
    count=len(live)
    bank=[]
    pref=0
    while live:
        sel=live[-1]
        q=[e for j,e in enumerate(P) if sel>>j&1]
        w,f=whole(n,F,q,ports)
        pref+=f
        local=[[] for _ in range(n)]
        for (u,v),c in zip(F,w): local[u].append(c); local[v].append(c)
        for u,c in zip(ports,w[len(F):len(F)+3]): local[u].append(c)
        lab=dict(zip(active,w[len(F)+3:]))
        for u,c in lab.items(): local[u].append(c)
        assert all(len(set(cs))==len(cs)==3 for cs in local)
        assert all(min(local[u])<2 for u in ports)
        S=[set(cs)-{0,1} for cs in local]
        assert all(S[u]&S[v]<={c} for (u,v),c in zip(F,w))
        good=sum(1<<j for j,(u,v) in enumerate(P)
                 if lab[u]==lab[v] and S[u]&S[v]<={lab[u]})
        assert sel&~good==0
        live=[z for z in live if z&~good]
        bank.append(good)
        digest.update(bytes((n,p,len(parts),*parts,t,len(w),*w)))
    # Independent reverse-order exhaustion, including a separate graph
    # connectivity test that does not reuse any cut masks.
    checked=0
    for z in pair(active[::-1],True):
        adj=[set() for _ in range(n)]
        for u,v in F+[e for j,e in enumerate(P) if z>>j&1]:
            adj[u].add(v); adj[v].add(u)
        seen={0}; stack=[0]
        while stack:
            for v in adj[stack.pop()]-seen:
                seen.add(v); stack.append(v)
        if len(seen)==n:
            assert any(not (z&~good) for good in bank)
            checked+=1
    assert checked==count
    return count,len(bank),pref

# Exhaustively check the palette-gluing rule used to take products.
# A strong parent sees <=1 OTHER strong at the core port and <=2 at
# the lobe port; an ordinary parent sees <=2 on each side.
from itertools import permutations
strong=set(range(2,6))
cases=0
for bridge in range(6):
    for km in range(3 if bridge<2 else 2):
        for lm in range(3):
            avail=sorted(strong-{bridge})
            for A in combinations(avail,km):
                for B in combinations(avail,lm):
                    assert any(not(set(A)&{dict(zip(avail,perm))[b] for b in B})
                               for perm in permutations(avail))
                    cases+=1
print("checked interface cases",cases,flush=True)

lcounts={5:1,7:15,9:215,11:3592,13:72574,15:1663119}
digest=sha256()
grand=0
for n in (1,3,5,7,9,11):
    nc=nw=np=nt=0
    for p in range(1,n+1):
        for parts in partitions(n-p):
            for t in range(n):
                c,w,h=face(n,p,parts,t)
                nc+=c; nw+=w; np+=h; nt+=1
    print("core n,templates,connected chord pairings,witnesses,preferred:",
          n,nt,nc,nw,np,flush=True)
    # The port order is (t, first path end, last path end). Include every
    # ordered lobe-size triple; numbers are decorated, NOT isomorphism counts.
    triples=[(a,b,26-n-a-b) for a in lcounts for b in lcounts
             if 26-n-a-b in lcounts]
    total=nc*sum(prod(lcounts[k] for k in row) for row in triples)
    grand+=total
    print("ordered decorated whole-graph products:",total,flush=True)
print("decorated products across all core sizes:",grand,
      "checked core bank SHA256:",digest.hexdigest())
```
