```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def cores(s,d):
    # Mark the common s-clique of two leaves in different branches.
    # Enumerate up to permutations within this clique and its complement.
    pairs=list(combinations(range(d),2))
    ps=list(permutations(range(d)))
    tr=[[sum(1<<p[i] for i in bits(m)) for m in range(1<<d)] for p in ps]
    for g in range(1<<len(pairs)):
        edges=[pairs[i] for i in bits(g)]
        images=[sum(1<<pairs.index(tuple(sorted((p[i],p[j])))) for i,j in edges)
                for p in ps]
        if min(images)<g: continue
        autos=[t for t,y in zip(tr,images) if y==g]
        for rows in combinations_with_replacement(range(1<<d),s):
            if any(tuple(sorted(t[r] for r in rows))<rows for t in autos[1:]): continue
            C=[((1<<s)-1)^(1<<i) | (r<<s) for i,r in enumerate(rows)]
            C += [sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(d)]
            for i,j in edges: C[s+i]|=1<<(s+j); C[s+j]|=1<<(s+i)
            yield C

def copy(A,s,k):
    def path(v,avail,h):
        if h==1: return (v,)
        for w in bits(A[v]&avail):
            tail=path(w,avail^(1<<w),h-1)
            if tail: return (v,)+tail
    def clique(chosen,opts,shared,left):
        if not left:
            for v in bits(shared):
                p=path(v,shared^(1<<v),k)
                if p: return chosen,p
            return
        while opts.bit_count()>=left:
            bit=opts&-opts; opts-=bit; v=bit.bit_length()-1
            common=shared&A[v]
            if common.bit_count()>=k+left-1:
                found=clique(chosen+(v,),opts&A[v],common,left-1)
                if found: return found
    full=(1<<len(A))-1
    return clique((),full,full,s)

class OutOfTime(Exception): pass

def run(k,s,d,seconds):
    start=monotonic(); deadline=start+seconds
    c=s+d; U=1<<c; S=(1<<s)-1
    if k==6:
        b=10; groups=list(range(b)); anchors=[4,6]
        E=[(0,j) for j in (1,2,3)]+[(j,4+2*(j-1)+h) for j in (1,2,3) for h in (0,1)]
        orders=[(4,6),(8,9)]
    else:
        b=6; groups=[0,1,2,2,3,3]; anchors=[2,3]
        E=[(0,1),(0,2),(0,3),(1,4),(1,5)]; orders=[(2,3)]
    m=b+d; n=s+m
    rhs=comb(s,2)+s*m+((5*m+1)//6 if k==5 else m-m//10)
    ng=max(groups)+1
    weight=[groups.count(i) for i in range(ng)]
    T=[0]*b
    for x,y in E: T[x]|=1<<y; T[y]|=1<<x
    rel=[[0]*ng for _ in range(ng)]
    for i,j in combinations(range(b),2):
        if T[i]>>j&1: continue
        g,h=groups[i],groups[j]
        rel[g][h]=rel[h][g]=max(rel[g][h],s-int(bool(T[i]&T[j])))
    sup=[sum(1<<z for z in range(U) if z&m==m) for m in range(U)]
    cheap=[sum(1<<z for z in range(U) if z.bit_count()<=v) for v in range(c+1)]
    full=cheap[-1]; stats=Counter(); hit=None
    def check_time():
        if monotonic()>deadline: raise OutOfTime()
    def solve_core(C):
        nonlocal hit
        ec=sum(x.bit_count() for x in C)//2
        budget=rhs-1-ec-len(E)
        om=[0]*U
        for mask in range(1,U):
            v=(mask&-mask).bit_length()-1; r=mask^(1<<v)
            om[mask]=max(om[r],1+om[r&C[v]])
        coremiss=[]
        for x,y in combinations(range(c),2):
            if C[x]>>y&1: continue
            z=om[C[x]&C[y]]
            if z<s-2: return
            if z<s: coremiss.append((sup[(1<<x)|(1<<y)],s-z))
        # Non-neighbors of a tree vertex have at most one mutually
        # adjacent tree witness in its open neighborhood (the tree is triangle-free).
        valid=[z for z in range(U) if om[z]>=s-1 and
               all(om[z&C[x]]>=s-1 for x in bits((U-1)^z))]
        dom=[]
        for i in range(ng):
            need=max(rel[i])
            dom.append(sum(1<<z for z in valid if om[z]>=need and
                           (i not in anchors or z&S==S)))
        universals=[sup[1<<x] for x in range(c) if C[x].bit_count()==c-1]
        @lru_cache(None)
        def support(z,h):
            if not h: return full
            if om[z]<h: return 0
            if z.bit_count()==h: return sup[z]
            ans=0
            for i in bits(z): ans|=support(z^(1<<i),h)
            return ans
        def search(D):
            nonlocal hit
            stats["nodes"]+=1
            if stats["nodes"]%512==0: check_time()
            while True:
                if not all(D): return
                mins=[next(t for t in range(s-1,c+1) if cheap[t]&a) for a in D]
                spare=budget-sum(w*t for w,t in zip(weight,mins))
                if spare<0: return
                D=[a&cheap[min(c,t+spare//w)] for a,t,w in zip(D,mins,weight)]
                old=D[:]
                # Binary arc consistency, including long-distance leaf constraints.
                for i in range(ng):
                    for j in range(i+1,ng):
                        h=rel[i][j]
                        if not h: continue
                        ai=aj=0
                        for z in bits(D[i]):
                            t=support(z,h)&D[j]
                            if t: ai|=1<<z; aj|=t
                        D[i]=ai; D[j]=aj
                        if not ai: return
                for i,j in orders:
                    D[i]&=(1<<D[j].bit_length())-1
                    if not D[i]: return
                    D[j]&=-(D[i]&-D[i])
                    if not D[j]: return
                if any(all(not (a&~u) for a in D) for u in universals): return
                for need,h in coremiss:
                    if h==1:
                        if not any(a&need for a in D): return
                    elif not any(D[groups[i]]&need and D[groups[j]]&need for i,j in E): return
                if old==D: break
            undecided=[i for i,a in enumerate(D) if a.bit_count()>1]
            if undecided:
                i=min(undecided,key=lambda j:D[j].bit_count())
                for z in bits(D[i]):
                    nxt=D[:]; nxt[i]=1<<z; search(nxt)
                    if hit: return
                return
            M=[D[i].bit_length()-1 for i in groups]
            A=C[:]+[z|(t<<c) for z,t in zip(M,T)]
            for i,z in enumerate(M):
                for v in bits(z): A[v]|=1<<(c+i)
            assert sum(v.bit_count() for v in A)//2<rhs
            stats["assignments"]+=1
            # Every required edge of the target lies in a K_(s+2).
            nonedges=[(x,y) for x,y in combinations(range(n),2) if not(A[x]>>y&1)]
            for x,y in nonedges:
                t=A[x]&A[y]; core=t&(U-1); block=t>>c
                if om[core]>=s: continue
                if any(om[core&M[i]]>=s-1 for i in bits(block)): continue
                if not any(block>>i&block>>j&1 and om[core&M[i]&M[j]]>=s-2 for i,j in E):
                    return
            stats["common_clique_pass"]+=1
            if copy(A,s,k): return
            stats["free"]+=1
            for x,y in nonedges:
                A[x]|=1<<y; A[y]|=1<<x
                p=copy(A,s,k)
                A[x]^=1<<y; A[y]^=1<<x
                if not p: return
            hit=(k,s,n,rhs,C,M,E)
        search(dom)
        support.cache_clear()
    try:
        for C in cores(s,d):
            check_time(); stats['cores_started']+=1
            if k==5:
                # The core complement is a star forest iff it has no
                # triangle and no (not necessarily induced) 4-vertex path.
                F=[((U-1)^(1<<i))^z for i,z in enumerate(C)]
                if any(F[i].bit_count()>1 and F[j].bit_count()>1
                       for i in range(c) for j in bits(F[i])): continue
            solve_core(C)
            if hit: break
        status="COUNTEREXAMPLE" if hit else "EXHAUSTED"
    except OutOfTime:
        status="partial"
    print((k,s,d),status,dict(stats),hit,round(monotonic()-start,1),flush=True)
    return hit

for k,s,d,seconds in [(6,4,2,12),(6,4,3,65),(6,4,4,85),
                       (5,4,5,45),(6,5,3,40),(5,5,3,20)]:
    # s>4 here tests only graphs without universal vertices, not all graphs.
    if run(k,s,d,seconds): break
```
