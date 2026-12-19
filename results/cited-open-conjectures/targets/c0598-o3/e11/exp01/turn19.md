```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def mask(it): return sum(1 << i for i in set(it))
def add(h,t): return tuple(a | ((t>>i & 1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle = tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j & 1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]): h[i]|=1<<j; h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))

def groups(u,cols,S):
    a=[u]
    for i in S: a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a

@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n: return (0,)
    old=traces(tuple(v%(1<<(n-1)) for v in h[:-1]))
    T=old+tuple(v|(1<<(n-1)) for v in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad: u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def components(h,S):
    ans=[]
    while S:
        a=S&-S
        while True:
            w=a
            for i in bits(a): w |= h[i]&S
            if w==a: break
            a=w
        ans.append(a); S &= ~a
    return ans

def orientations(h):
    for S in cb(range(len(h)),6):
        A=mask(S)
        if any((h[i]&A).bit_count()!=2 for i in S) or len(components(h,A))!=1: continue
        for i in S:
            for j in bits(h[i]&A):
                p=[i,j]
                while len(p)<6:
                    p.append(next(bits(h[p[-1]]&A&~(1<<p[-2]))))
                yield tuple(p)

def experiment(label,tail,extra,seconds):
    start=monotonic()
    h=cycle
    for t in tail:
        assert t in traces(h)
        h=add(h,t)
    n=len(h); pm=(1<<n)-1; T=traces(h); nt=len(T); U=(1<<nt)-1
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7)]+extra
    orients=list(orientations(h))
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if all(k not in b for b in b2): continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()): f[a] |= g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]): ok[e][i] &= ~v
    R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
    N=list(h)+list(T)
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    def J(*vs): return idx[tuple(sorted(vs))]
    nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
    M=[{J(*d) for d in product(*(nb[i] for i in c))} for c in C]
    full=(1<<(n+nt))-1
    W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    for B in orients:
        j=J(*B[::2]); ob=mask(B[1::2])
        W[j] &= ~mask(r for r in bits(W[j]) if (N[r]&ob).bit_count()==2)

    with Solver(name='mc') as s:
        top=nt
        def var():
            nonlocal top
            top+=1
            return top
        put=s.add_clause
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])): put([-i-1,-j-1])
        sv=[{r:var() for r in bits(w)} for w in W]
        for c,r in req: put([sv[idx[c]][r]] if r in sv[idx[c]] else [])
        for row in sv:
            put(list(row.values()))
            for r,v in row.items():
                if r>=n: put([-v,r-n+1])
        # Minimum-order filter: N(v) is never contained in N[w].
        # For an outside vertex, a second vertex of the same trace is allowed.
        for i in range(n):
            for j in range(n):
                if i!=j and not h[i]&~(h[j]|1<<j):
                    put([z+1 for z in bits(cols[i]&~cols[j])])
            for j,t in enumerate(T):
                if not h[i]&~t:
                    put([-j-1]+[z+1 for z in bits(cols[i]&ok[0][j])])
                if not t&~(h[i]|1<<i):
                    put([-j-1]+[z+1 for z in bits((U^cols[i])&ok[1][j])])
        # Conditional on the supplied connected-domination exclusion.
        for size in (5,6):
            for S in cb(range(n),size):
                A=mask(S); co=components(h,A)
                missed=mask(i for i,a in enumerate(h) if not (a|1<<i)&A)
                u=U
                for j in S: u &= ~cols[j]
                if size==6:
                    if not missed and len(co)==1: put([i+1 for i in bits(u)])
                else:
                    for i,t in enumerate(T):
                        if not missed&~t and all(t&a for a in co):
                            put([-i-1]+[z+1 for z in bits(u&ok[0][i])])

        # Transfer the turn-18 necessary reply, even if y is an unpinned
        # winning robber. Use only a positive existence implication: unknown
        # edges between two types cannot be treated as forced adjacency.
        # Full branch: move FROM root/5. Empty branch: move FROM odds/y.
        transfers=set(); counts=[0,0]
        for B in orients:
            ja=J(*B[::2]); jo=J(*B[1::2]); jr=J(*B[1:4])
            ab=mask(B[::2]); ob=mask(B[1::2]); bm=ab|ob
            for x in range(n):
                if x in B or h[x]&bm!=ob or x not in sv[ja]: continue
                xm=1<<x
                for mode in (0,1):
                    if mode and B[5] not in sv[jr]: continue
                    d=J(B[0],B[1],x) if not mode else J(B[0],B[2],B[3])
                    target=(B[2],B[5]) if not mode else (B[1],B[4],B[5],x)
                    good=mask(z for z in sv[d] if z not in B and z!=x
                              and N[z]&(bm|xm)==mask(target))
                    if mode: good &= R[B[5]]
                    for y in bits(W[jo]&R[x]):
                        if y in B or y==x or N[y]&bm!=(ab if mode else 0): continue
                        ante=[sv[ja][x],sv[jo][y]]
                        if mode: ante.append(sv[jr][B[5]])
                        # Both surviving masks have bit 7 set.
                        reply=good&R[y]
                        code=(tuple(sorted(ante)),d,reply)
                        if code not in transfers:
                            transfers.add(code); counts[mode]+=1
                            put([-v for v in ante]+[sv[d][z] for z in bits(reply)])
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:
                if c==d: continue
                for r,v in sv[c].items():
                    a=W[d]&R[r]; w=aux.get(a)
                    if w is None:
                        if a.bit_count()==1: w=row[a.bit_length()-1]
                        else:
                            w=var(); put([-w]+[row[z] for z in bits(a)])
                        aux[a]=w
                    put([-v,w])
        print(label,"pins",n,"outside types",nt,"new reply implications",counts,
              "built seconds",round(monotonic()-start,2),flush=True)
        s.conf_budget(18000)
        res=s.solve_limited()
        if res is False:
            print(label,"UNBOUNDED EXCLUSION for minimum-order counterexample",flush=True)
            return
        print(label,"unbounded relaxation",res,flush=True)

        # For order <= K, count each distinct realized trace only once.
        # All caps become tighter by one simultaneously as K decreases.
        # A guard pair must miss >=4; each pin has >=11 neighbors and >=15
        # other nonneighbors. Duplicates can only increase the counted totals.
        maxK=48; minK=29
        pad=[var() for _ in range(maxK-minK)]
        caps={}
        def addcap(a,base):
            caps[a]=max(caps.get(a,0),base)
        addcap(U,n)
        for i,pin in enumerate(h):
            degree=pin.bit_count()
            addcap(cols[i],degree+16)
            addcap(U^cols[i],n-1-degree+12)
            for j in range(i):
                addcap(cols[i]|cols[j],(pin|h[j]|1<<i|1<<j).bit_count()+4)
        for a,b in caps.items():
            lits=[i+1 for i in bits(a)]+pad
            if maxK-b<0: put([])
            elif maxK-b<len(lits): s.add_atmost(lits,maxK-b)
        best=None
        def query(K,budget):
            un=maxK-K
            s.conf_budget(budget)
            return s.solve_limited(assumptions=pad[:un]+[-l for l in pad[un:]])
        for K in (35,31,33,37,39,41,43,45,47):
            if monotonic()-start>seconds or (best is not None and K<=best): continue
            r=query(K,3000)
            if r is False: best=K
            print(label,"order <=",K,"UNSAT" if r is False else "SAT relaxation" if r else "unknown",
                  "seconds",round(monotonic()-start,2),flush=True)
        K=30 if best is None else best+1
        while K<=maxK and monotonic()-start<seconds-2:
            r=query(K,18000)
            print(label,"retry order <=",K,"status",r,"seconds",round(monotonic()-start,2),flush=True)
            if r is not False: break
            best=K; K+=1
        print(label,"largest certified excluded order this run",best,flush=True)

# The last 0 is the extra vertex missing the whole simultaneous witness core,
# forced at the first connected-domination split of each surviving case in 18.
experiment("empty / independent rotated witnesses",
           [42,64,164,146,137,0],
           [((0,1,6),8),((2,3,6),9),((4,5,6),10)],103)
experiment("full / adjacent reflected witnesses",
           [42,85,242,489,0],
           [((0,2,3),8),((1,2,4),9)],103)
```
