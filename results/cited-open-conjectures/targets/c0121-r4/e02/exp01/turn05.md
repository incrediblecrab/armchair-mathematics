```python
from itertools import combinations
from functools import cache
from time import monotonic
from collections import Counter

def test(N):
    n=N-3
    pairs=list(combinations(range(N),2))
    bd={t for t in pairs if t[1]-t[0] in (1,N-1)}
    arcs=[t for t in pairs if t not in bd]
    ai={t:i for i,t in enumerate(arcs)}
    def arc(a,b): return min(a,b),max(a,b)
    def cross(t,s):
        a,b=t; c,d=s
        return a<c<b<d or c<a<d<b
    X={t:{s for s in arcs if cross(t,s)} for t in arcs}
    @cache
    def triang(a,b):
        if b-a<2: return (0,)
        out=[]
        for c in range(a+1,b):
            m=sum(1<<ai[s] for s in ((a,c),(c,b)) if s in ai)
            out.extend(m|l|r for l in triang(a,c) for r in triang(c,b))
        return tuple(out)
    Ts=triang(0,N-1)
    seen=set()
    units=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    zero=(0,)*n
    reps=total_vars=height_terms=max_size=0
    sat=Counter()
    for tm in Ts:
        if tm in seen: continue
        T=[t for i,t in enumerate(arcs) if tm>>i&1]
        for k in range(N):
            seen.add(sum(1<<ai[arc((a+k)%N,(b+k)%N)] for a,b in T))
        reps+=1
        edges=set(T)|bd
        # The k-th bit is the distance under the unit split at the two
        # boundary gaps named by T[k]; use all splits of this adapted chart.
        ds={t:sum(1<<k for k,(a,b) in enumerate(T)
                  if (a<t[0]<=b)!=(a<t[1]<=b)) for t in pairs}
        col=[Counter() for s in T]
        for a,b,c in combinations(range(N),3):
            sides=[(a,b),(b,c),(a,c)]
            if not set(sides)<=edges: continue
            for s,t in zip(sides,sides[1:]+sides[:1]):
                if t in T: col[T.index(t)][s]+=1
                if s in T: col[T.index(s)][t]-=1
        for i in range(n):
            for j in range(n):
                assert sum(v*((ds[s]>>j)&1) for s,v in col[i].items())==-2*(i==j)
        B=[tuple(c[s] for s in T) for c in col]  # list of columns
        @cache
        def pf(mask):
            if not mask: return 1
            a=mask & -mask; i=a.bit_length()-1; rem=mask^a
            z=0; sign=1; other=rem
            while other:
                b=other & -other; other^=b
                z+=sign*B[b.bit_length()-1][i]*pf(rem^b); sign=-sign
            return z
        allbits=(1<<n)-1
        if n%2==0:
            assert abs(pf(allbits))==1
            sat["unit determinant"]+=1
        else:
            g=tuple(((-1)**a+(-1)**b)//2 for a,b in T)
            assert any(g) and all(sum(g[j]*B[j][i] for j in range(n))==0 for i in range(n))
            for j,v in enumerate(g):
                if v: assert abs(pf(allbits^(1<<j)))==1
            sat["unit circuit, primitive deletions"]+=1
        pf.cache_clear()

        # Exact positive Ptolemy recurrence, recording each term as
        # x^(g+B*h). The two branches have bitmask shifts fixed by
        # their deficits in split distance. Verify the offsets in the
        # actual coefficient-free Laurent coordinates at each recursion.
        memo={s:(zero,(0,)) for s in bd}
        memo.update({s:(units[i],(0,)) for i,s in enumerate(T)})
        def expand(t):
            if t in memo: return memo[t]
            a,b=t; k=next(i for i,s in enumerate(T) if s in X[t])
            s=T[k]; c,d=s
            both=ds[t]&ds[s]
            branches=[]
            for l,r in [(arc(a,c),arc(b,d)),(arc(a,d),arc(b,c))]:
                shift=both & ~(ds[l]|ds[r])
                gl,hl=expand(l); gr,hr=expand(r)
                offset=tuple(x+y-int(i==k) for i,(x,y) in enumerate(zip(gl,gr)))
                branches.append((shift,offset,hl,hr))
            branches.sort(key=lambda v:v[0])
            (sh0,g,_,_),(sh1,g1,_,_)=branches
            assert sh0==0 and sh1!=0
            assert tuple(v-u for u,v in zip(g,g1))==tuple(
                sum(B[j][i] for j in range(n) if sh1>>j&1) for i in range(n))
            H=set()
            for shift,_,hl,hr in branches:
                for u in hl:
                    for v in hr:
                        assert not(u&v or shift&(u|v))
                        H.add(shift|u|v)
            # If some split lengths are positive and the rest zero, the
            # maximizing face has all positive-length bits clear. A path
            # from h down to 0 stays on that face.
            assert 0 in H
            for h in H-{0}:
                bits=h
                while bits:
                    l=bits&-bits; bits^=l
                    if h^l in H: break
                else: raise AssertionError((T,t,h,sorted(H)))
            memo[t]=(g,tuple(H))
            return memo[t]
        for t in arcs:
            g,H=expand(t)
            total_vars+=1; height_terms+=len(H); max_size=max(max_size,len(H))
    assert len(seen)==len(Ts)
    print("A"+str(n),"triangulations",len(Ts),"rotation representatives",reps,
          "factor expansions",total_vars,"height terms",height_terms,
          "largest support before projection",max_size,"subset saturation",dict(sat),flush=True)

tic=monotonic()
for N in range(7,14):
    test(N)
print("seconds",round(monotonic()-tic,2))
```
