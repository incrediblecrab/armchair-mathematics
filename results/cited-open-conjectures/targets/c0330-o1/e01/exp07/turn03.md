```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def parts(R, lim):
    if not R:
        yield ()
    else:
        for i in range(1, min(R,lim)+1):
            for tail in parts(R-i,i):
                yield (i,)+tail

# Each core part is a diagonal rook cell of singletons. Fringe colors
# are arbitrary subsets of individual core vertices, not just of parts.
shapes = [(0,), (2,1), (2,5,2), (6,5,3)]
base = [1,0,1,3]
families = []
for k in range(2,6):
    for ids in combinations_with_replacement(range(4),k):
        f = sum(len(shapes[i]) for i in ids)
        if f<=12:
            families.append((ids,f,sum(base[i] for i in ids)))

def search(ds,s,st):
    p,t = len(ds),sum(ds)
    a,h = p-s,t-s
    D = 2*sum(comb(d,2) for d in ds)+3-h*(h-2)
    if D<=0:
        return
    b = ds.count(1)
    # Each color misses at most a parts; across distinct components the
    # union of the missed parts has size at most a. For a=1, distinct
    # missed singleton parts must therefore all occur in one component.
    if (a==0 and b) or (a==1 and b>3):
        return
    st["core_parameters"]+=1
    gs,offsets=[],[]
    off=0
    for d in ds:
        offsets.append(off)
        gs.append(((1<<d)-1)<<off)
        off+=d
    core=(1<<t)-1
    singles=sum(g for g,d in zip(gs,ds) if d==1)
    @lru_cache(None)
    def L(U):
        return sum(bool(g&U) for g in gs)
    @lru_cache(None)
    def colors(degree):
        if degree>t:
            return ()
        return tuple(v for A in combinations(range(t),degree)
                     if L(v:=sum(1<<j for j in A))>=s)
    # Break within-part and equal-part symmetries fixing previous colors.
    @lru_cache(maxsize=16384)
    def options(history,degree):
        sameverts=[]
        sameparts=[]
        rep={}
        for g,d,o in zip(gs,ds,offsets):
            H=tuple((u&g)>>o for u in history)
            last={}
            for j in range(d):
                sig=tuple(v>>j&1 for v in H)
                if sig in last:
                    sameverts.append((1<<(o+last[sig]),1<<(o+j)))
                last[sig]=j
            if (d,H) in rep:
                sameparts.append((rep[d,H],o,(1<<d)-1))
            rep[d,H]=o
        return tuple(v for v in colors(degree)
                     if all(not(v&y) or v&x for x,y in sameverts)
                     and all(((v>>i)&M)>=((v>>j)&M) for i,j,M in sameparts))

    def graph(ids,cs):
        A=[core^g for g in gs for _ in bits(g)]
        off=0
        for j in ids:
            for i,N in enumerate(shapes[j]):
                v=t+off+i
                c=cs[off+i]
                A.append(c | (N<<(t+off)))
                for x in bits(c):
                    A[x]|=1<<v
            off+=len(shapes[j])
        return A

    def cliques(A):
        ZD=[(0,core)]
        for z in range(t,len(A)):
            ZD += [(Z|1<<z,U&A[z]) for Z,U in ZD if not Z&~A[z]]
        return ZD

    def classify(A):
        n=len(A)
        ZD=cliques(A)
        miss=[(x,y) for x,y in combinations(range(n),2) if not A[x]>>y&1]
        for x,y in miss:
            U=A[x]&A[y]
            if not any(not Z&~U and Z.bit_count()+L(V&U)>=s for Z,V in ZD):
                return "common_clique_fails"
        def has(B,x=-1,y=-1):
            ZZ=ZD if x==-1 else cliques(B)
            extra=(1<<x|1<<y) if 0<=x<y<t else 0
            seen=set()
            for v in range(n):
                for w in bits(B[v]&~((1<<(v+1))-1)):
                    U=B[v]&B[w]
                    if U.bit_count()<s:
                        continue
                    for u in bits(B[v]^(1<<w)):
                        V=U&B[u]
                        if V.bit_count()<s:
                            continue
                        for z in bits(B[w]&~((1<<v)|(1<<u))):
                            T=V&B[z]
                            if T.bit_count()<s or T in seen:
                                continue
                            seen.add(T)
                            for Z,W in ZZ:
                                if Z&~T:
                                    continue
                                M=T&W
                                need=s-Z.bit_count()
                                if L(M)>=need or (extra and (M&extra)==extra
                                        and 2+L(M&A[x]&A[y])>=need):
                                    return True
            return False
        if has(A):
            return "already_contains"
        for x,y in miss:
            B=A.copy()
            B[x]|=1<<y
            B[y]|=1<<x
            if not has(B,x,y):
                return "free_not_saturated"
        return "SATURATED"

    for ids,f,lo in families:
        if lo>=D or h+f<5 or not (h+f)%2 or b>a*f:
            continue
        shape_seq=[shapes[i] for i in ids]
        # If a component contains a vertex with exactly s core neighbors,
        # all vertices outside the component in the fringe contain that
        # whole color. Thus every singleton must be missed somewhere in
        # this component, or it is universal.
        forced=[b>a*len(S) for S in shape_seq]
        floors=[1 if len(S)==1 or force else 0 for S,force in zip(shape_seq,forced)
                for _ in S]
        budget=(D-1-lo)//2 - (sum(floors)-ids.count(0))
        if budget<0:
            continue
        starts=[]; ends=[]; cnums=[]
        for j,S in enumerate(shape_seq):
            l=len(starts)
            starts.extend([l]*len(S))
            ends.extend([l+len(S)]*len(S))
            cnums.extend([j]*len(S))
        st["shape_profiles"]+=1
        def rec(cs,extra,common):
            i=len(cs)
            if i==f:
                if singles&common:
                    return
                A=graph(ids,cs)
                n=len(A); e=sum(N.bit_count() for N in A)//2
                m=n-s; bound=comb(s,2)+s*m+(m+3)//2
                assert e<bound and all(N.bit_count()<n-1 for N in A[:t])
                st["incidence_representatives"]+=1
                res=classify(A)
                st[res]+=1
                if res=="SATURATED":
                    print("CANDIDATE",dict(parts=ds,shape_ids=ids,colors=cs,
                          n=n,s=s,m=m,e=e,bound=bound,adjacency=A),flush=True)
                return
            l,r=starts[i],ends[i]
            for inc in range(min(extra,t-s-floors[i])+1):
                for c in options(cs,s+floors[i]+inc):
                    if any(L(c&u)<s for u in cs[:l]):
                        continue
                    newcommon=common&c
                    if (newcommon&singles).bit_count()>(f-i-1)*a:
                        continue
                    if i+1==r and any(u.bit_count()==s for u in (*cs[l:],c)):
                        w=singles&c
                        for u in cs[l:]:
                            w &= u
                        if w:
                            continue
                    rec(cs+(c,),extra-inc,newcommon)
        rec((),budget,core)

total=Counter()
for s in range(4,11):
    st=Counter()
    for a in range(3):
        p=s+a
        for R in range(10):
            for rs in parts(R,R):
                if len(rs)<=p:
                    ds=tuple(1+i for i in rs)+(1,)*(p-len(rs))
                    search(ds,s,st)
    total.update(st)
    print("multipartite",s,dict(st),flush=True)
print("TOTAL",dict(total),flush=True)
```
