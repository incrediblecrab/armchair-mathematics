```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bm(it):
    return sum(1 << i for i in it)

def experiment(h, seconds):
    rows = [(i,(i+2)%5) for i in range(5) for _ in range(1+(i<h))]
    rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
    A = [bm(j for j,z in enumerate(rows) if i in z) for i in range(5)]
    V = A + [x for z in combinations(range(len(rows)),3) if (x:=bm(z)) not in A]
    n = len(V)
    U = (1<<n)-1
    N = [bm(j for j,y in enumerate(V) if not x&y) for x in V]
    M = [(1<<i)|z for i,z in enumerate(N)]
    safe = [U^z for z in M]
    sat = Solver(name='g4', bootstrap_with=[[i+1] for i in range(5)])
    counts = Counter()
    cuts = set()
    incompat = [0]*n
    pairbad = {}
    def cut(p):
        key = tuple(sorted(i for i in p if i>=5))
        if key in cuts: return
        assert len(set(p))==6 and all((not V[p[i]]&V[p[j]])==(j==i+1)
                                    for i,j in combinations(range(6),2))
        cuts.add(key)
        sat.add_clause([-i-1 for i in key])
        if len(key)==2:
            a,b=key
            incompat[a] |= 1<<b
            incompat[b] |= 1<<a
        if len(key)==3:
            for a,b in combinations(key,2):
                r=next(i for i in key if i!=a and i!=b)
                pairbad[a,b]=pairbad.get((a,b),0)|(1<<r)

    # Exhaust every P6 using at most three non-anchor vertices. Fix the
    # positions and order of its anchors, then intersect exact adjacency
    # and nonadjacency masks for each remaining position.
    for k in (1,2,3):
        for pos in combinations(range(6),6-k):
            other=sorted(set(range(6))-set(pos))
            for vals in permutations(range(5),6-k):
                if vals[0]>vals[-1]: continue
                if any(bool(N[v]>>w&1)!=(j==i+1)
                       for (i,v),(j,w) in combinations(zip(pos,vals),2)): continue
                p=dict(zip(pos,vals))
                def fill(t):
                    if t==k:
                        cut(tuple(p[j] for j in range(6)))
                        return
                    j=other[t]
                    B=U&~31
                    for i,v in p.items():
                        B &= N[v] if abs(i-j)==1 else safe[v]
                    for w in ids(B):
                        p[j]=w
                        fill(t+1)
                        del p[j]
                fill(0)
    def possible(q):
        a,b,c=q
        return (safe[a]&safe[b]&safe[c]&~(incompat[a]|incompat[b]|incompat[c]|
                pairbad.get((a,b),0)|pairbad.get((a,c),0)|pairbad.get((b,c),0)))
    for a,b,c in combinations(range(n),3):
        if (incompat[a]>>b|incompat[a]>>c|incompat[b]>>c|pairbad.get((a,b),0)>>c)&1:
            continue
        S=possible((a,b,c))
        if not S&31:
            sat.add_clause([-i-1 for i in (a,b,c) if i>=5]+[r+1 for r in ids(S)])
            counts['non-domination']+=1

    nv=n
    def var():
        nonlocal nv
        nv+=1
        return nv
    # A connected P6-free graph has diameter <=4. Every retained
    # vertex has a walk of length <=4 from anchor zero, with passes.
    reach={0:1}
    for _ in range(4):
        nxt={}
        for i in range(n):
            prev=[reach[j] for j in ids(M[i]) if j in reach]
            if not prev: continue
            z=var(); nxt[i]=z
            sat.add_clause([-z,i+1]); sat.add_clause([-z,*prev])
        reach=nxt
    for i in range(n): sat.add_clause([-i-1]+([reach[i]] if i in reach else []))

    def paths(S,limit):
        def rec(v,F,p):
            X=F&N[v]
            if len(p)==5:
                for w in ids(X):
                    if p[0]<w: yield p+(w,)
            else:
                for w in ids(X): yield from rec(w,F&~N[v],p+(w,))
        z=0
        for v in ids(S):
            for p in rec(v,S^(1<<v),(v,)):
                yield p
                z+=1
                if z==limit: return
    def dil(S):
        z=S
        for i in ids(S): z|=N[i]
        return z

    states={}; starts=set()
    def state(q,r):
        if (q,r) not in states:
            z=states[q,r]=var()
            sat.add_clause([-z,r+1])
        return states[q,r]
    def game(sel):
        C=list(combinations(ids(sel),3))
        S={q:possible(q) for q in C}
        R={q:sel&s for q,s in S.items()}
        C.sort(key=lambda q:(R[q].bit_count(),sum(i>=5 for i in q),q))
        why={}
        def explain(q):
            active=[(q,r) for r in ids(sel&S[q])]
            done=set()
            while active:
                key=active.pop()
                if key in done: continue
                done.add(key)
                c,r=key
                d,B,bd=why[key]
                cl=[-state(c,r)]+[i+1 for i in ids(bd)]
                if d is not None:
                    cl.extend(-i-1 for i in d if i>=5)
                    for w in ids(B&S[d]):
                        cl.append(state(d,w))
                        if sel>>w&1:
                            assert (d,w) in why
                            active.append((d,w))
                sat.add_clause(cl)
            if q not in starts:
                starts.add(q)
                sat.add_clause([-i-1 for i in q if i>=5]+[state(q,r) for r in ids(S[q])])
            counts['proof-state uses']+=len(done)
            return True
        if not R[C[0]]: return explain(C[0])
        groups={}
        for q in C:
            for k in (1,2):
                for H in combinations(q,k): groups.setdefault(H,[]).append(q)
        macros=[]
        for H,group in groups.items():
            W=U
            for i in H: W &= safe[i]
            L=W&sel
            while L:
                K=L&-L
                while (v:=K|(L&dil(K)))!=K: K=v
                L ^= K
                macros.append((K,dil(K)&W&~K,group))
        E=None
        while True:
            changed=False
            for K,bd,group in macros:
                if K.bit_count()==1: d=None
                else:
                    d=next((x for x in group if not K&R[x]),None)
                    if d is None: continue
                for c in group:
                    bad=R[c]&K
                    if not bad: continue
                    R[c]^=bad
                    for r in ids(bad): why[c,r]=(d,K,bd)
                    if not R[c]: return explain(c)
                    changed=True
            if changed: continue
            J={d:dil(r) for d,r in R.items()}
            if E is None:
                # A matching into a three-element destination, including
                # passes. Generate destinations directly, not all pairs.
                E={}
                for c in C:
                    D=set()
                    a,b,e=c
                    for u in ids(M[a]&sel):
                        for v in ids(M[b]&sel&~(1<<u)):
                            for w in ids(M[e]&sel&~((1<<u)|(1<<v))):
                                D.add(tuple(sorted((u,v,w))))
                    E[c]=sorted(D,key=lambda d:R[d].bit_count())
            for c in C:
                for d in E[c]:
                    bad=R[c]&~J[d]
                    if not bad: continue
                    R[c]^=bad
                    for r in ids(bad): why[c,r]=(d,M[r],0)
                    if not R[c]: return explain(c)
                    changed=True
            if not changed: return False

    start=monotonic()
    ans='TIME_SLICE'
    while monotonic()-start<seconds:
        if not sat.solve():
            ans='EXHAUSTED'
            break
        sel=bm(x-1 for x in sat.get_model() if 0<x<=n)
        counts['models']+=1
        P=list(paths(sel,100))
        if P:
            for p in P: cut(p)
            continue
        counts['games']+=1
        if not game(sel):
            ans=('NEEDS_FULL_CERTIFICATE',[V[i] for i in ids(sel)])
            break
    print('h',h,'pool',0,'anchors',A,ans,dict(counts),'path support sizes',
          dict(Counter(map(len,cuts))),'state variables',len(states),
          'game seconds',round(monotonic()-start,2),flush=True)
    sat.delete()

for h,sec in ((2,65),(1,75),(0,85)):
    experiment(h,sec)
```
