```python
from functools import lru_cache
from collections import Counter, deque
from random import Random
from time import monotonic
from pysat.solvers import Solver
import hashlib

# Test all gap profiles simultaneously, even with arbitrarily many uncolored
# vertices per gap. The cyclic object below is only a certificate template:
# a SAT result transfers to every acyclic instantiation. An UNSAT result
# must be investigated by finite unrolling, not reported as a counterexample.
start = monotonic()
@lru_cache(None)
def bits(x):
    out=[]
    while x:
        b=x&-x
        out.append(b.bit_length()-1)
        x-=b
    return tuple(out)

def key(x): return tuple(sorted(set(x)))
D=[sum(1<<h for h in range(16) if not h&~p) for p in range(16)]
has=[sum(1<<h for h in range(16) if h&c==c) for c in range(16)]
@lru_cache(None)
def pull(a,c):
    return sum(1<<h for h in range(16) if (a>>(h|c))&1)

@lru_cache(None)
def lattice(X):
    J=set()
    for x in X: J|={x}|{x|y for y in J}
    L=set()
    for x in sorted(J): L|={x}|{x&y for y in L}
    return tuple(sorted(L))

def words(w=(),cnt=()):
    if len(w)==8:
        yield (0,)+w+(0,)
        return
    for j in range(min(4,len(cnt)+1)):
        if j==len(cnt):
            yield from words(w+(1<<j,),cnt+(1,))
        elif cnt[j]==1:
            yield from words(w+(1<<j,),cnt[:j]+(2,)+cnt[j+1:])

def skeletons(c):
    P=[0]
    for b in c[1:]: P.append(P[-1]|b)
    def visit(v,X,W,G):
        L=lattice(X)
        if not v:
            yield (1,)+W,(L,)+G
            return
        d=D[P[v-1]]
        for a in key(x&has[c[v]] for x in L):
            Y=key([t&d for t in X]+[pull(a,c[v])&d])
            yield from visit(v-1,Y,(a,)+W,(L,)+G)
    yield from visit(8,(32767,),(32767,),())

@lru_cache(None)
def minimal(xs):
    ans=[]
    for x in sorted(xs,key=lambda y:(y.bit_count(),y)):
        if not any(t&x==t for t in ans): ans.append(x)
    return tuple(ans)

@lru_cache(None)
def maxhist(a):
    H=bits(a)
    return tuple(h for h in H if all(j==h or j&h!=h for j in H))

def template(c,W,G):
    col=[]; win=[]; stage=[]; alive=[]
    for g in range(9):
        fut=0
        for b in c[g+1:]: fut|=b
        for t,values,b in [(2*g,(W[g],),c[g]),(2*g+1,G[g],0)]:
            for a in values:
                col.append(b); win.append(a); stage.append(t)
                alive.append(has[15^fut])
    col.append(0); win.append(32767); stage.append(18); alive.append(has[15])
    return col,win,stage,alive

def certify(c,W,G,m=2,limit=25000):
    col,A,L,live=template(c,W,G)
    n=len(A)
    K=[a&d for a,d in zip(A,live)]
    # If each node has <=m maximal viable winners, store a dominating
    # virtual history. A history missing an expired color needs no tracking.
    if all(len(maxhist(k))<=m for k in K):
        return "width",n,0
    T=[pull(a,b) for a,b in zip(A,col)]
    N=0; cnf=[]
    def var():
        nonlocal N
        N+=1
        return N
    R=[[[var() if k>>h&1 else 0 for h in range(16)] for q in range(m)] for k in K]
    assert R[0][0][0]
    cnf.append([R[0][0][0]])
    dispatch={}
    for v in range(n-1):
        if not K[v]: continue
        # Same-gap edges include both orders between distinct profile types.
        # Edges to the same type at the same stage can preserve the input bit.
        # Omitting them from supports is legitimate: they are always safe.
        dest=[w for w in range(n) if L[w]>L[v] or
              (L[v]%2 and L[w]==L[v] and w!=v)]
        # If every potential live history here is dead upon entering w, w
        # is automatically safe too. Such edges will be replayed as dead.
        dest=[w for w in dest if any(live[w]>>(h|col[w])&1 for h in bits(K[v]))]
        S={h:sum(1<<w for w in dest if T[w]>>h&1) for h in bits(A[v])}
        M=minimal(key(S.values()))
        if M==(0,): continue
        U=sorted({w for s in M for w in bits(s)})
        for q in range(m):
            guards={}
            for w in U:
                gs=[]
                for b in range(m):
                    a=var(); gs.append(a)
                    for h in bits(K[v]):
                        j=h|col[w]
                        if live[w]>>j&1:
                            z=R[w][b][j]
                            cl=[-a,-R[v][q][h]]
                            cnf.append(cl+[z] if z else cl)
                guards[w]=gs
            sel=[]
            for s in M:
                z=var(); sel.append(z)
                for w in bits(s): cnf.append([-z]+guards[w])
            cnf.append(sel)
            dispatch[v,q]=(M,sel,guards)
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        solver.conf_budget(limit)
        ans=solver.solve_limited()
        if ans is not True:
            return ("unsat" if ans is False else "unknown"),n,len(cnf)
        yes={x for x in solver.get_model() if x>0}
    # Replay without R. Recover an actual witness mask, then allow Eve
    # EVERY later or same-gap successor safe for that witness. If no guarded
    # action was needed, find a witness whose successors are all automatic.
    todo=deque([(0,0,0)]); seen={(0,0,0)}
    while todo:
        v,q,h=todo.popleft()
        assert h!=15 and A[v]>>h&1
        if not live[v]>>h&1 or v==n-1: continue
        same=L[v]%2
        later=[w for w in range(n) if L[w]>L[v] or (same and L[w]==L[v])]
        d=dispatch.get((v,q))
        if d:
            M,sel,guards=d
            picked=next(s for z,s in zip(sel,M) if z in yes)
        else:
            picked=0; guards={}
        def automatic(w):
            return w==v or not any(live[w]>>(j|col[w])&1 for j in bits(K[v]))
        x=next(x for x in bits(A[v]) if all(automatic(w) or picked>>w&1
                    for w in later if T[w]>>x&1))
        for w in later:
            if not (T[w]>>x&1): continue
            j=h|col[w]
            if not live[w]>>j&1:
                assert j!=15 and A[w]>>j&1
                continue
            b=q if w==v else next(b for b,z in enumerate(guards[w]) if z in yes)
            u=(w,b,j)
            if u not in seen:
                seen.add(u); todo.append(u)
    return "sat",n,len(cnf)

allcases=[]
for i,c in enumerate(words()):
    for rank,(W,G) in enumerate(skeletons(c)):
        allcases.append((i,rank,c,W,G))
assert len(allcases)==111869
Random(264918).shuffle(allcases)
stats=Counter(); byindex=Counter(); digest=hashlib.sha256(); peak=(0,)
first_unknown=None
for i,rank,c,W,G in allcases:
    result,n,sz=certify(c,W,G)
    stats[result]+=1; byindex[i]+=1
    digest.update(f"{i}/{rank}/{result}\n".encode())
    if sz>peak[0]: peak=(sz,n,i,rank,c,W)
    if result=="unknown" and first_unknown is None: first_unknown=(i,rank,c,W)
    if result=="unsat":
        print("UNBOUNDED TEMPLATE UNSAT, not yet an acyclic counterexample:",
              "word, rank, c, W, gap alphabets:",i,rank,c,W,G,flush=True)
        break
    if sum(stats.values())>=6000 or monotonic()-start>215: break
print("unbounded-gap certificates, shuffled skeleton prefix:",sum(stats.values()),dict(stats))
print("words represented:",len(byindex),"min/max tested per represented word:",
      min(byindex.values()),max(byindex.values()))
print("largest CNF (clauses, types, word index, skeleton rank, c, W):",peak)
print("first unresolved resource limit:",first_unknown)
print("ledger SHA256:",digest.hexdigest(),"seconds:",round(monotonic()-start,2))
```
