```python
from functools import lru_cache
from itertools import product
from math import prod
from random import Random
from time import monotonic
from pysat.solvers import Solver
import hashlib, json

# Self-contained: no files from earlier runs are needed.
start = monotonic()
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

D = [sum(1 << h for h in range(16) if not h & ~p) for p in range(16)]
has = [sum(1 << h for h in range(16) if h & c == c) for c in range(16)]
end = 32767

@lru_cache(65536)
def pull(a,c):
    return sum(1 << h for h in range(16) if a >> (h|c) & 1)

@lru_cache(65536)
def lattice(X):
    # All nonconstant positive formulas in the generators (CNF).
    joins = set()
    for x in X:
        joins |= {x} | {a|x for a in joins}
    vals = set()
    for x in sorted(joins):
        vals |= {x} | {a&x for a in vals}
    return tuple(sorted(vals))

def key(it):
    return tuple(sorted(set(it)))

@lru_cache(65536)
def need(a,future):
    # A history missing an expired color can never complete. Among all
    # other histories, inclusion is preserved on every subsequent path.
    live = a & has[15 ^ future]
    return max(int(bool(a)),sum(not any(j != h and h & j == h for j in bits(live))
                                for h in bits(live)))

def words(w=(),counts=()):
    if len(w)==8:
        yield (0,)+w+(0,)
    else:
        for i in range(min(4,len(counts)+1)):
            if i==len(counts):
                yield from words(w+(1<<i,),counts+(1,))
            elif counts[i]==1:
                yield from words(w+(1<<i,),counts[:i]+(2,)+counts[i+1:])

def census(c,index):
    P,F = [0]*10,[0]*10
    for v in range(1,10):
        P[v] = P[v-1]|c[v]
    for v in reversed(range(9)):
        F[v] = F[v+1]|c[v+1]

    def child(v,X,a):
        d = D[P[v-1]]
        return key([x & d for x in X]+[pull(a,c[v]) & d])

    @lru_cache(None)
    def dp(v,X):
        # Rows: all profiles, those certified positional by dominating masks,
        # those certified two-state by dominating masks. Columns: r=0,...,4.
        L = lattice(X)
        gap = (len(L),sum(need(a,F[v])<=1 for a in L),
               sum(need(a,F[v])<=2 for a in L))
        A = [[0]*5 for _ in range(3)]
        robust = 0
        if not v:
            for row in A:
                row[0]=1
            robust=1
        else:
            for a in key(x & has[c[v]] for x in L):
                B,b = dp(v-1,child(v,X,a))
                width = need(a,F[v])
                for i in range(3):
                    if i==0 or width<=i:
                        for r in range(5):
                            A[i][r] += B[i][r]
                if width<=2:
                    robust+=b
        # An arbitrary new uncolored vertex in this gap has a lattice
        # value; adjoining that value does not enlarge the lattice.
        for i in range(3):
            for r in range(1,5):
                A[i][r] += gap[i]*A[i][r-1]
        return A,robust if gap[0]==gap[2] else 0

    X0=(end & D[P[8]],)
    A,robust=dp(8,X0)
    # Choose one skeleton uniformly by exact integer rank. Its index/rank
    # identifies all colored W values without persisting an external file.
    rank=Random(139903+index).randrange(A[0][0])
    rem,X=rank,X0
    W=[1]+[None]*8+[end]
    G=[None]*9
    for v in reversed(range(9)):
        G[v]=lattice(X)
        if v:
            for a in key(x & has[c[v]] for x in G[v]):
                Y=child(v,X,a)
                n=dp(v-1,Y)[0][0][0]
                if rem<n:
                    W[v],X=a,Y
                    break
                rem-=n
            else:
                raise AssertionError("rank")
    assert rem==0
    dp.cache_clear()
    return A,robust,(index,rank,c,tuple(W),G)

tot=[[0]*5 for _ in range(3)]
robust=0
samples=[]
for i,c in enumerate(words()):
    A,b,sample=census(c,i)
    samples.append(sample)
    robust+=b
    for j in range(3):
        for r in range(5):
            tot[j][r]+=A[j][r]
assert len(samples)==105
print("exact distinct ordered W profiles (r=0..4), all 105 colored words:")
for label,row in zip(("all","domination-certified <=1","domination-certified <=2"),tot):
    print(label,row)
print("colored skeletons domination-certified <=2 for every number and placement of uncolored vertices:",
      robust,"of",tot[0][0],flush=True)

def layers(c,W,G,slots):
    # A slot contains *all* gap-profile choices in parallel. There are no
    # edges within a slot. Thus one expanded DAG tests a Cartesian product
    # of profiles, not one independently sampled uncolored assignment.
    levels=[]
    for g in range(9):
        levels.append([(c[g],W[g])])
        for _ in range(slots.count(g)):
            levels.append([(0,a) for a in G[g]])
    levels.append([(0,end)])
    colors,values,level=[],[],[]
    for i,lev in enumerate(levels):
        for col,a in lev:
            colors.append(col); values.append(a); level.append(i)
    return colors,values,level

def exact(colors,W,level,m):
    n=len(W)
    T=[pull(a,c) for a,c in zip(W,colors)]
    later=[[j for j in range(v+1,n) if level[j]>level[v]] for v in range(n)]
    supports=[]
    prefix=0
    for v in range(n-1):
        prefix|=colors[v]
        S={h:sum(1<<j for j in later[v] if T[j]>>h & 1)
           for h in bits(D[prefix] & has[colors[v]])}
        vals=sorted({S[h] for h in bits(W[v])},key=lambda x:(x.bit_count(),x))
        mins=[]
        for s in vals:
            assert s
            if not any(t & s == t for t in mins):
                mins.append(s)
        # Exact backward check, without enumerating the minimal covers:
        # all covers intersect a set B iff B contains some mask's support.
        for h,s in S.items():
            won=(any(t & s == t for t in mins) if mins
                 else all(s>>j & 1 for j in later[v]))
            assert won==bool(W[v]>>h & 1)
        supports.append(mins)

    N=0
    def var():
        nonlocal N
        N+=1
        return N
    R={(v,q,h):var() for v in range(n) for q in range(m) for h in bits(W[v])}
    clauses=[[R[0,0,0]]]
    guards,selectors={},{}
    for v,mins in enumerate(supports):
        if not mins:
            continue  # W[v] empty: no winning controller may reach v.
        dest=set(j for s in mins for j in bits(s))
        for q in range(m):
            for j in sorted(dest):
                gs=[]
                for b in range(m):
                    g=var()
                    gs.append(g)
                    for h in bits(W[v]):
                        t=R.get((j,b,h|colors[j]))
                        cl=[-g,-R[v,q,h]]
                        clauses.append(cl if t is None else cl+[t])
                guards[v,q,j]=gs
            sels=[]
            for s in mins:
                z=var()
                sels.append(z)
                for j in bits(s):
                    clauses.append([-z]+guards[v,q,j])
            clauses.append(sels)
            selectors[v,q]=sels
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        solver.conf_budget(30000)
        ans=solver.solve_limited()
        if ans is not True:
            return ans
        yes={x for x in solver.get_model() if x>0}
    # Replay every successor in the selected support. For any actual cover,
    # choose a member in its intersection with this support and write b on
    # its incoming edge. Fresh intermediate Adam vertices may preserve q.
    H=[[set() for q in range(m)] for v in range(n)]
    H[0][0].add(0)
    for v in range(n):
        for q,hist in enumerate(H[v]):
            if not hist:
                continue
            assert all(h!=15 and W[v]>>h & 1 for h in hist)
            if v==n-1:
                continue
            s=next(s for z,s in zip(selectors[v,q],supports[v]) if z in yes)
            for j in bits(s):
                b=next(b for b,g in enumerate(guards[v,q,j]) if g in yes)
                H[j][b].update(h|colors[j] for h in hist)
    return True

cases=[]
for i,rank,c,W,G in samples:
    # Select the largest four-slot product among a fixed set of central
    # interleavings. Distinct test cases have distinct colored words.
    slots=max(((2,3,4,5),(3,4,4,5),(3,4,5,6),(2,3,3,4),(4,5,5,6)),
              key=lambda a:prod(len(G[g]) for g in a))
    cases.append((prod(len(G[g]) for g in slots),i,rank,c,W,G,slots))
cases.sort(key=lambda t:(-t[0],t[1]))
ledger=[]
for size,i,rank,c,W,G,slots in cases:
    if monotonic()-start>225:
        break
    col,a,lev=layers(c,W,G,slots)
    two=exact(col,a,lev,2)
    one=exact(col,a,lev,1) if two is True else None
    ledger.append((i,rank,slots,size,len(a),two,one))
    if two is False:
        print("UNSAT CANDIDATE: order, colored W, slots, complete slot alphabets:",
              c,W,slots,[G[g] for g in slots],flush=True)
        break
print("ledger (word index, skeleton rank, gap slots, profiles in product, core vertices, 2-SAT, 1-SAT):")
print(ledger)
print("distinct r=4 profiles excluded by these two-state product tests:",
      sum(x[3] for x in ledger if x[5] is True))
print("elapsed",round(monotonic()-start,2))
```
