```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4
import numpy as np

M = [0,1,1,1,1,18,20,24,104,164,194,104,164,194,120,18833,9249,4673,46616,32888]
extra = [32872,46649,103002,103130,173116,173244,229406,262369,458982,507823,
         507855,556945,589569,613138,643658,643690,655179,683284,713772,713836,720685,805249]
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def union(it):
    return reduce(or_,it,0)
B = len(M)
A0 = M.copy()
for i,s in enumerate(M):
    for j in bits(s):
        A0[j] |= 1<<i
N0 = [a|1<<i for i,a in enumerate(A0)]
# An abstract seed-type may have used edges unavailable at the original seed
# vertex. Give each such type its own representative; do NOT force it to be a
# twin. An UNSAT for static coexistence is independent of multiplicity/order.
P = sorted(set(N0)|set(extra))
k = len(P)
n = B+k
V = (1<<n)-1
old = (1<<B)-1
assert n<=64
S = Glucose4()
E = {}
for i,j in combinations(range(B,n),2):
    E[i,j] = len(E)+1
sel = {v:len(E)+1+v-B for v in range(B,n)}
# Use selectors only for path cuts: the same constraints can extract a small
# unconditionally forbidden set of full types if positive coexistence fails.
for x in sel.values():
    S.add_clause([x,-x])
S.set_phases(list(E.values())+list(sel.values()))

def graph(pos,active):
    A = [a for a in A0]+[0]*k
    for v in bits(active&~old):
        m = P[v-B]
        A[v] = m
        for i in bits(m):
            A[i] |= 1<<v
    for (i,j),e in E.items():
        if e in pos and active>>i&1 and active>>j&1:
            A[i] |= 1<<j
            A[j] |= 1<<i
    return A

def enumerate_paths(A,active):
    N = [a|1<<i for i,a in enumerate(A)]
    def walk(p,av):
        v = p[-1]
        if len(p)==5:
            for j in bits(av&A[v]&~((1<<(p[0]+1))-1)):
                yield p+(j,)
        else:
            for j in bits(av&A[v]):
                yield from walk(p+(j,),av&~N[v])
    for i in bits(active):
        yield from walk((i,),active^(1<<i))

cuts = Counter()
deadline = monotonic()+235
def model(active):
    ass = [s if active>>i&1 else -s for i,s in sel.items()]
    while monotonic()<deadline:
        S.conf_budget(1800)
        ok = S.solve_limited(assumptions=ass)
        if ok is None:
            continue
        if not ok:
            return 'UNSAT',None
        A = graph({v for v in S.get_model() if v>0},active)
        added = 0
        for p in enumerate_paths(A,active):
            t = sorted(v for v in p if v>=B)
            assert len(t)>=2
            S.add_clause([-sel[v] for v in t]+[
                (-1 if A[i]>>j&1 else 1)*E[i,j] for i,j in combinations(t,2)])
            cuts['P6 with '+str(len(t))+' exterior vertices'] += 1
            added += 1
            if added==180:
                break
        if not added:
            return 'SAT',A
    return 'UNKNOWN',None

def restricted(A,check_all=False):
    # With all cops on the seed, safety is independent of all exterior-exterior
    # edges. Adding such edges can only HELP the robber in this restricted game.
    # This monotonicity does not apply when the cops may leave the seed.
    N = [a|1<<i for i,a in enumerate(A)]
    h = n if check_all else B
    U = (1<<h)-1
    adj = [tuple(bits(s&U)) for s in N[:h]]
    @lru_cache(maxsize=20000)
    def spread(s):
        return union(N[j] for j in bits(s))
    @lru_cache(None)
    def pair(a,b):
        rem = V & ~(N[a]|N[b])
        safe = [rem & ~s for s in N[:h]]
        x = safe
        while True:
            w = [spread(s) for s in x]
            y = [reduce(and_,(w[j] for j in adj[i]),s) for i,s in enumerate(safe)]
            if y==x:
                return x
            x = y
    def replies(T,r):
        a,b,c = T
        return N[r] & pair(a,b)[c] & pair(a,c)[b] & pair(b,c)[a]
    def tests():
        for i in range(4):
            C = tuple(c for c in range(4) if c!=i)
            for T in sorted({tuple(sorted(t)) for t in product(*(adj[c] for c in C))}):
                yield i,T
    return replies,tests

def fixed(A):
    N = [a|1<<i for i,a in enumerate(A)]
    adj = [list(bits(s)) for s in N]
    z = np.array(N,dtype=np.uint64)
    safe = np.uint64(V)^(z[:,None,None]|z[None,:,None]|z[None,None,:])
    tri = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
    hist = []
    x = safe
    while True:
        t = x[tri]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        w = np.zeros_like(x)
        for i in range(n):
            np.bitwise_or(w,z[i],out=w,where=(x&np.uint64(1<<i))!=0)
        for ax in range(3):
            y = np.moveaxis(w,ax,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[t],axis=0)
                                      for t in adj]),0,ax)
        w &= safe
        if np.array_equal(w,x):
            return hist
        x = w

status,A = model(V)
print("joint static realization: seed order, distinct selected types, status, certified cuts:",
      B,k,status,dict(cuts),flush=True)
if status=='UNSAT':
    core = [i for i in sel if sel[i] in (S.get_core() or [])]
    active = old|sum(1<<i for i in core)
    status,_ = model(active)
    assert status=='UNSAT'
    for i in core:
        status,_ = model(active^(1<<i))
        if status=='UNSAT':
            active ^= 1<<i
        elif status=='UNKNOWN':
            break
    print("order-independent forbidden full-type family (over fixed seed):",
          [P[i-B] for i in bits(active&~old)],flush=True)
elif status=='SAT':
    print("first realization earlier-neighbor masks after the seed:",
          [A[i]&((1<<i)-1) for i in range(B,n)],flush=True)
    print("first realization oriented P6 = 0, unrestricted three-cop fixed point:",fixed(A),flush=True)
    # Force guarded strategies for failed seed moves, not just common safe
    # replies. Each game cut says that SOME currently absent edge in a
    # sufficient cut is necessary. Greedy deletion produces much shorter
    # cuts than blocking the whole model. All future path cuts remain exact.
    rounds = 0
    absent = lambda G: [t for t in E if not (G[t[0]]>>t[1]&1)]
    while monotonic()<deadline:
        rep,tests = restricted(A)
        fail = [(i,T) for i,T in tests() if not rep(T,4+i)]
        if not fail:
            print("all seed moves jointly realized; masks after seed:",
                  [A[i]&((1<<i)-1) for i in range(B,n)],flush=True)
            print("oriented P6 = 0, unrestricted fixed point:",fixed(A),flush=True)
            rep,tests = restricted(A,True)
            hist = Counter()
            for i,T in tests():
                hist[i,bool(rep(T,4+i))] += 1
            print("all unrestricted first moves: (omission, joint exact reply exists), counts",
                  sorted(hist.items()),flush=True)
            break
        if rounds==0:
            print("first realization seed-move failures by omission:",dict(Counter(i for i,T in fail)),flush=True)
        for i,T in fail[:2]:
            G = A.copy()
            def toggle(es):
                for a,b in es:
                    G[a] ^= 1<<b
                    G[b] ^= 1<<a
            def shrink(es):
                if not es:
                    return []
                toggle(es)
                f,_ = restricted(G)
                possible = bool(f(T,4+i))
                if not possible:
                    return []
                toggle(es)
                if len(es)==1:
                    return es
                mid = len(es)//2
                return shrink(es[:mid])+shrink(es[mid:])
            required = shrink(absent(A))
            S.add_clause([E[t] for t in required])
            cuts['required guard-strategy edge'] += 1
        status,A = model(V)
        rounds += 1
        if status!='SAT':
            print("one representative per type, joint seed-guard strategies:",status,flush=True)
            break
    print("game-refinement models and cuts:",rounds,dict(cuts),flush=True)
S.delete()
```
