```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic

# Certify gaplessness at arbitrary powers. Use FORMAL, independent endpoint
# weights, not just the numerical alternating grading. The checks involve
# the seed and paths only; no degree bound enters.
def edge(a,b):
    return (a,b) if a<b else (b,a)

def cross(A,B):
    a,b=A; c,d=B
    return a<c<b<d or c<a<d<b

def seed_orbits(N,diags):
    @lru_cache(None)
    def triang(a,b):
        if b-a<=2: return ((),)
        result=[]
        for i in range(a+1,b):
            add=tuple(D for D in ((a,i),(i,b)) if D[1]-D[0]>1)
            for L in triang(a,i):
                for R in triang(i,b):
                    result.append(tuple(sorted(L+R+add)))
        return tuple(result)
    unseen=set(triang(0,N-1))
    triang.cache_clear()
    syms=[{(a,b):edge((s*a+k)%N,(s*b+k)%N) for a,b in diags}
          for s in (-1,1) for k in range(N)]
    while unseen:
        T=unseen.pop()
        orbit={tuple(sorted(g[x] for x in T)) for g in syms}
        unseen.difference_update(orbit)
        yield T,len(orbit)

def pfaff(B,indices):
    @lru_cache(None)
    def f(S):
        if not S: return 1
        a=S[0]
        return sum((1 if j%2 else -1)*B[a][S[j]]*f(S[1:j]+S[j+1:])
                   for j in range(1,len(S)) if B[a][S[j]])
    res=f(indices)
    f.cache_clear()
    return res

def test(n):
    N=n+3; diags=[D for D in combinations(range(N),2) if 1<D[1]-D[0]<N-1]
    eps=tuple(1<<(6*i) for i in range(N))
    single=set(eps)|{-z for z in eps}
    double={v+w for v in single for w in single}
    # Base 64 has no ambiguous signed forms here: each expression below
    # has at most six signed unit vectors, even before cancellations.
    stats=Counter(); shapes=Counter(); multipos=Counter()
    for T,size in seed_orbits(N,diags):
        stats["seed reps"]+=1; stats["labelled seeds"]+=size
        ix={e:i for i,e in enumerate(T)}; B=[[0]*n for _ in T]
        for a,b,c in combinations(range(N),3):
            sides=((a,b),(b,c),(a,c))
            if all(D in ix or D[1]-D[0] in (1,N-1) for D in sides):
                for X,Y in zip(sides,sides[1:]+sides[:1]):
                    if X in ix and Y in ix:
                        i,j=ix[X],ix[Y]; B[i][j]=1; B[j][i]=-1
        kernel=0
        if n%2:
            k=tuple(((-1)**a+(-1)**b)//2 for a,b in T)
            assert all(sum(x*y for x,y in zip(row,k))==0 for row in B)
            p=next(i for i,v in enumerate(k) if v)
            assert abs(k[p])==1
            keep=tuple(i for i in range(n) if i!=p)
            kernel=sum(1<<i for i,v in enumerate(k) if v)
        else:
            keep=tuple(range(n))
        assert abs(pfaff(B,keep))==1  # unimodular transverse minor
        H=[eps[a]+eps[b] for a,b in T]
        active={}
        for i in range(n):
            for j in range(n):
                if not B[i][j]: continue
                a,b=T[i]; c,d=T[j]
                fixed=a if a in (c,d) else b
                moving_i=b if fixed==a else a
                moving_j=d if fixed==c else c
                # Positive increments change only the chosen endpoint;
                # on negative increments that endpoint stays fixed.
                active[i,j]=((eps[moving_i],eps[moving_j]) if B[i][j]>0
                             else (eps[fixed],eps[fixed]))
                L,R=active[i,j]
                assert R-L==(H[j]-H[i] if B[i][j]>0 else 0)
        arcs=[]
        for A in diags:
            a,b=A
            def order(i):
                u,v=T[i]
                if not a<u<b: u,v=v,u
                return (u-a)%N+(a-v)%N
            P=tuple(sorted((i for i,D in enumerate(T) if cross(A,D)),key=order))
            if len(P)<3: continue
            for R in (P,P[::-1]):
                for i,j,l in zip(R,R[1:],R[2:]):
                    # This proves that positive-increment slopes telescope
                    # for every subsegment, not just every complete path.
                    assert active[i,j][1]==active[j,l][0]
            I=sum(1<<i for i in P)
            arcs.append((A,I,P,{i:t for t,i in enumerate(P)}))

        @lru_cache(None)
        def end_cert(x,y,privU,privV):
            # x is the overlap endpoint; y is its inward common neighbor.
            # Allowed u_x is bounded by maxima of lowers and minima of uppers.
            # Record each bound's FORMAL slope under shifting total counts.
            lo=[0,H[x]]; hi=[0,H[x]]
            if privU>=0:
                (lo if B[privU][x]==1 else hi).append(H[privU])
            if privV>=0:
                (hi if B[privV][x]==1 else lo).append(H[x]-H[privV])
            # For a transport starting at x, each upper slope is the
            # active endpoint plus ONE signed endpoint weight. Likewise for
            # a lower bound when transport ends at x. This, plus telescoping,
            # makes a long comparison a sum of only two signed weights.
            depart=active[x,y][0]; arrive=active[y,x][1]
            assert all(v-depart in single for v in hi)
            assert all(v-arrive in single for v in lo)
            # Zero-length comparisons must be verified separately.
            assert all(u-l in double for u in hi for l in lo)
            return True

        for (A,I,P,posP),(D,J,Q,posQ) in combinations(arcs,2):
            K=I&J; s=K.bit_count()
            if s<2 or I==K or J==K or cross(A,D): continue
            S=[i for i in P if (K>>i)&1]
            i0,i1=posP[S[0]],posP[S[-1]]
            j0,j1=posQ[S[0]],posQ[S[-1]]
            direction=1 if j0<j1 else -1
            assert i1-i0==s-1 and (j1-j0)*direction==s-1
            assert all(Q[j0+t*direction]==x for t,x in enumerate(S))
            for x,y,u,v in ((S[0],S[1],i0-1,j0-direction),
                            (S[-1],S[-2],i1+1,j1+direction)):
                privU=P[u] if 0<=u<len(P) else -1
                privV=Q[v] if 0<=v<len(Q) else -1
                assert end_cert(x,y,privU,privV)
            stats["eligible rep-pairs"]+=1; stats["labelled eligible pairs"]+=size
            shapes[s]+=size
            if n%2 and kernel&~(I|J)==0: multipos[s]+=size
        stats["distinct local endpoint checks"]+=end_cert.cache_info().currsize
        end_cert.cache_clear()
    return stats,shapes,multipos

for n in range(5,12):
    start=monotonic(); stats,shapes,unpinned=test(n)
    print("A",n,dict(stats),"labelled cases by overlap",dict(sorted(shapes.items())),
          "kernel-unpinned by overlap",dict(sorted(unpinned.items())),
          "seconds",round(monotonic()-start,1),flush=True)
```


