```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def bm(it):
    return sum(1<<i for i in it)

def search(h,p,seconds):
    start=monotonic()
    rows=[tuple(sorted((i,(i+2)%5))) for i in range(5) for _ in range(1+(i<h))]
    rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
    d=len(rows); ground=(1<<d)-1
    A=[bm(j for j,z in enumerate(rows) if i in z) for i in range(5)]
    T=A+[s for k in range(3,max(-1,2-p),-1) for z in combinations(range(d),k)
         if (s:=bm(z)) not in A and (s or p<7)]
    m=len(T); alltypes=(1<<m)-1
    V=[]; typ=[]; group=[]
    for i,t in enumerate(T):
        a=len(V)
        V.extend(t|u<<d for z in combinations(range(p),3-t.bit_count()) for u in [bm(z)])
        group.append(((1<<(len(V)-a))-1)<<a)
        typ.extend([i]*(len(V)-a))
    n=len(V); U=(1<<n)-1
    N=[bm(j for j,y in enumerate(V) if not x&y) for x in V]
    M=[a|1<<i for i,a in enumerate(N)]
    safe=[U^a for a in M]
    index={t:i for i,t in enumerate(T)}
    autos=set()
    for shift,sign in product(range(5),(1,-1)):
        imgs=[tuple(sorted((shift+sign*v)%5 for v in z)) for z in rows]
        keys=sorted(set(imgs))
        old=[[i for i,z in enumerate(imgs) if z==k] for k in keys]
        new=[[i for i,z in enumerate(rows) if z==k] for k in keys]
        if any(len(x)!=len(y) for x,y in zip(old,new)): continue
        for perm in product(*(permutations(x) for x in new)):
            f=dict(pair for x,y in zip(old,perm) for pair in zip(x,y))
            autos.add(tuple(index[bm(f[j] for j in ids(v))] for v in T))
    sat=Solver(name='g4',bootstrap_with=[[i+1] for i in range(5)])
    nv=m
    def var():
        nonlocal nv
        nv+=1
        return nv
    for f in sorted(autos):
        eq=None
        for i,j in enumerate(f):
            if i<5 or i==j: continue
            pre=[] if eq is None else [-eq]
            sat.add_clause(pre+[i+1,-j-1])
            z=var()
            sat.add_clause(pre+[i+1,j+1,z]); sat.add_clause(pre+[-i-1,-j-1,z])
            eq=z
    @lru_cache(maxsize=40000)
    def proj(S):
        return bm(i for i,G in enumerate(group) if G&S)
    @lru_cache(maxsize=40000)
    def lift(B):
        S=0
        for i in ids(B): S|=group[i]
        return S
    def dil(S):
        R=S
        for i in ids(S): R|=N[i]
        return R
    def comps(S):
        while S:
            K=S&-S
            while (l:=K|(S&dil(K)))!=K: K=l
            yield K
            S^=K
    def paths(S,cap):
        def rec(v,F,P):
            B=N[v]&F
            if len(P)==5:
                for w in ids(B):
                    if P[0]<w: yield P+(w,)
            else:
                for w in ids(B): yield from rec(w,F&~N[v],P+(w,))
        z=0
        for v in ids(S):
            for P in rec(v,S^(1<<v),(v,)):
                yield P
                z+=1
                if z==cap: return
    cuts=set(); conf=[0]*m; pb={}
    def cut(P):
        key=tuple(sorted({typ[v] for v in P if typ[v]>=5}))
        if key in cuts: return
        assert len(set(P))==6 and all((not V[P[i]]&V[P[j]])==(j==i+1)
                                      for i,j in combinations(range(6),2))
        for f in autos:
            q=tuple(sorted(f[i] for i in key))
            if q in cuts: continue
            cuts.add(q); sat.add_clause([-i-1 for i in q])
            if len(q)==1: conf[q[0]]=alltypes
            if len(q)==2:
                a,b=q
                conf[a]|=1<<b; conf[b]|=1<<a
            if len(q)==3:
                for a,b in combinations(q,2):
                    c=next(i for i in q if i not in (a,b))
                    pb[a,b]=pb.get((a,b),0)|1<<c
    # Paths with at least three anchors, on a subpool of at most three
    # anonymous symbols. Larger supports are separated on demand.
    sample=bm(i for i,v in enumerate(V) if v>>(d+3)==0)
    for k in (1,2,3):
        for pos in combinations(range(6),6-k):
            other=sorted(set(range(6))-set(pos))
            for vals in permutations(range(5),6-k):
                if vals[0]>vals[-1]: continue
                if any(bool(N[v]>>w&1)!=(j==i+1)
                       for (i,v),(j,w) in combinations(zip(pos,vals),2)): continue
                P=dict(zip(pos,vals))
                def fill(t,B):
                    if t==k:
                        cut(tuple(P[j] for j in range(6))); return
                    j=other[t]; F=B
                    for i,v in P.items(): F &= N[v] if abs(i-j)==1 else safe[v]
                    for w in ids(F):
                        P[j]=w
                        fill(t+1,B&~lift(conf[typ[w]]))
                        del P[j]
                fill(0,sample&~31)
    @lru_cache(maxsize=30000)
    def ok(q):
        B=alltypes
        for i in q: B&=~conf[i]
        for a,b in combinations(q,2): B&=~pb.get((a,b),0)
        return B
    def types(H):
        return tuple(sorted({typ[i] for i in H}))
    def req(q):
        return [-i-1 for i in q if i>=5]
    stats=Counter()
    # Orbit-fold: if a representative x maps to a retained y in a
    # DIFFERENT trace and N(x) is contained in N[y], equivariance gives
    # such a y for every x in that orbit. Delete its members successively;
    # all dominators remain. A second cop resolves a nonadjacent fold.
    for i in range(5,m):
        x=next(ids(group[i]))
        for j in range(m):
            if i==j or conf[i]>>j&1: continue
            seen=set()
            for y in ids(group[j]):
                s=((V[x]&V[y])>>d).bit_count()
                if s in seen: continue
                seen.add(s)
                F=N[x]&safe[y]
                if F&31: continue
                q=tuple(sorted((i,j)))
                B=proj(F)&ok(q)
                if B&(1<<i|1<<j): continue
                sat.add_clause(req(q)+[r+1 for r in ids(B)])
                stats['fold clauses']+=1

    roots={}; domseen=set()
    def root(H):
        if H in roots: return roots[H]
        q=types(H); W=lift(ok(q))
        for v in H: W&=safe[v]
        # Quotient root candidates by the anonymous permutations fixing H.
        # Classes of anonymous symbols are their membership vectors in H.
        blocks={}
        for j in range(p):
            k=tuple((V[v]>>(d+j))&1 for v in H)
            blocks[k]=blocks.get(k,0)|1<<(d+j)
        reps={}
        for r in ids(W):
            key=(typ[r],tuple((V[r]&B).bit_count() for B in blocks.values()))
            reps.setdefault(key,r)
        Z={r:var() for r in reps.values()}
        sat.add_clause(req(q)+list(Z.values()))
        for r,z in Z.items(): sat.add_clause([-z,typ[r]+1])
        roots[H]=(W,Z)
        return W,Z

    def dominate(K,C,num):
        opts=sorted(C,key=lambda i:(K&safe[i]).bit_count())
        for i in opts:
            if not K&safe[i]: return (i,)
            if num==2:
                B=K&safe[i]
                j=next((v for v in opts if not B&safe[v]),None)
                if j is not None: return (i,j)

    def guard(H,S,C,model):
        W,Z=root(H)
        active=bm(i for i,z in Z.items() if z>len(model) or model[z-1]>0)
        if not W&S: return True
        blocked=False
        for K in comps(W&S):
            if not active&K: continue
            D=dominate(K,C,3-len(H))
            if D is None: continue
            joint=types(H+D); F=W&lift(ok(joint))
            boundary=proj(dil(K)&F&~K)
            B=F
            for v in D: B &= safe[v]
            alt=proj(B)
            if not lift(alt)&S and alt.bit_count()<boundary.bit_count(): boundary=alt
            assert not lift(boundary)&S
            tail=req(types(D))+[j+1 for j in ids(boundary)]
            for r in Z:
                if K>>r&1: sat.add_clause([-Z[r],*tail])
            blocked=True
        return blocked

    def adddom(D):
        q=types(D)
        B=U
        for v in D: B&=safe[v]
        Q=proj(B)&ok(q)
        for f in autos:
            left=tuple(sorted(f[i] for i in q))
            right=tuple(sorted(f[i] for i in ids(Q)))
            key=(left,right)
            if key not in domseen:
                domseen.add(key); sat.add_clause(req(left)+[i+1 for i in right])

    def reconnect(S):
        Ks=list(comps(S))
        if len(Ks)==1: return False
        for K in Ks:
            if K&1: continue
            r=next(ids(K))
            B=proj(dil(K)&~K)
            sat.add_clause([-typ[r]-1]+[i+1 for i in ids(B)])
        return True

    ans='TIME_SLICE'
    while monotonic()-start<seconds:
        if not sat.solve(): ans='EXHAUSTED'; break
        model=sat.get_model()
        S=lift(bm(x-1 for x in model if 0<x<=m))
        stats['models']+=1
        ps=list(paths(S,40))
        if ps:
            for P in ps: cut(P)
            continue
        if reconnect(S): continue
        stats['connected path-free']+=1
        C=list(ids(S))
        ds=0
        for i,j,k in combinations(C,3):
            if not S&safe[i]&safe[j]&safe[k]:
                adddom((i,j,k)); ds+=1
                if ds>=12: break
        if ds: continue
        improved=False
        for k in (1,2):
            for H in combinations(C,k):
                # Only one representative of an anonymous guard placement.
                used=0
                for v in H: used|=V[v]>>d
                if used&(used+1): continue
                if H not in roots:
                    W=S
                    for v in H: W&=safe[v]
                    if any(dominate(K,C,3-k) is None for K in comps(W)): continue
                if guard(H,S,C,model):
                    improved=True; break
            if improved: break
        if not improved:
            ans=('NEEDS_GAME', [T[i] for i in ids(proj(S))]); break
    print((h,p),ans,dict(stats),'path cuts',dict(Counter(map(len,cuts))),
          'guard modules',len(roots),'dom cuts',len(domseen),
          's',round(monotonic()-start,2),flush=True)
    sat.delete()

for h,p,t in ((2,2,20),(2,3,22),(2,4,22),(1,2,35),(1,3,40),(0,2,65),(0,3,65)):
    search(h,p,t)
```
