```python
from itertools import combinations as cb, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def run(layout,seconds):
    start=monotonic()
    p=sum(layout)
    m=p+4
    amax=max(layout)
    solver=Solver(name="g4")
    put=solver.add_clause
    nv=1
    put([1])
    def new():
        nonlocal nv
        nv+=1
        return nv
    def atmost(ls,k):
        nonlocal nv
        if k<0:
            put([])
        elif k<len(ls):
            enc=CardEnc.atmost(ls,k,top_id=nv,encoding=EncType.seqcounter)
            nv=max(nv,enc.nv)
            for c in enc.clauses: put(c)
    @lru_cache(None)
    def AND0(z):
        v=new()
        for x in z: put([-v,x])
        put([v]+[-x for x in z])
        return v
    def AND(ls):
        z=set(ls)
        if -1 in z or any(-i in z for i in z): return -1
        z.discard(1)
        if len(z)<2: return next(iter(z),1)
        return AND0(tuple(sorted(z)))
    def OR(ls):
        return -AND(-x for x in ls)
    # h[R][j-1] means there are at least j cores missing exactly R.
    # No universal cores; all s >= 4 are searched in one instance.
    H={}
    for R in range(1,16):
        cap=min(amax+4-R.bit_count(),m-2 if R.bit_count()>m-2 else 28)
        if R.bit_count()>m-2: cap=0
        if len(layout)>4: cap=min(cap,4)
        H[R]=[new() for _ in range(cap)]
        for x,y in zip(H[R],H[R][1:]): put([x,-y])
    hs=sum(H.values(),[])
    atmost([-x for x in hs],len(hs)-4)
    if len(layout)>4: atmost(hs,4)  # turn 2's bound for s >= 5
    pairs=list(cb(range(4),2))
    E={e:new() for e in pairs}
    pets=[]
    v=4
    for a in layout:
        pets.append(list(range(v,v+a)))
        v+=a
    for i in range(4):
        for j in range(4,m): E[i,j]=new()
    def edge(i,j):
        return E[min(i,j),max(i,j)]
    expensive=list(E.values())
    savings=[v for R,ls in H.items() for v in ls for _ in bits(R)]
    # cost(expensive)-L <= cutoff
    cutoff=(5*m+1)//6-1-sum(a*(a-1)//2 for a in layout)
    atmost([-v for v in expensive]+savings,10**9) if False else None
    # Use the smaller dual bound for the sequential counter.
    atmost(expensive+[-v for v in savings],len(savings)+cutoff) if (
        len(savings)+cutoff < len(expensive)-cutoff) else None
    if len(savings)+cutoff >= len(expensive)-cutoff:
        from pysat.card import EncType
        enc=CardEnc.atleast([-v for v in expensive]+savings,len(expensive)-cutoff,
                            top_id=nv,encoding=EncType.cardnetwrk)
        nv=max(nv,enc.nv)
        for c in enc.clauses: put(c)
    for i in range(4):
        ds=[v for R,ls in H.items() if R>>i&1 for v in ls]
        incident=[v for e,v in E.items() if i in e]
        atmost(ds+[-v for v in incident],len(incident)-1)
    for a in pets:
        if len(a)==1: put([edge(i,a[0]) for i in range(4)])
    perms=list(permutations(range(4)))
    for f in range(64):
        if any(sum(((f>>pairs.index(tuple(sorted((q[i],q[j])))))&1)<<j0
                   for j0,(i,j) in enumerate(pairs)) < f for q in perms):
            put([E[e]*(-1 if f>>k&1 else 1) for k,e in enumerate(pairs)])
    def order(i,j):
        # numeric 4-bit adjacency mask at i <= that at j
        for b in range(4):
            same=[OR([AND([edge(k,i),edge(k,j)]),AND([-edge(k,i),-edge(k,j)])])
                  for k in range(b+1,4)]
            put([-t for t in same]+[-edge(b,i),edge(b,j)])
    for a in pets:
        for i,j in zip(a,a[1:]): order(i,j)
    for a,b in zip(pets,pets[1:]):
        if len(a)==len(b): order(a[0],b[0])

    # Exact common-clique test using D(U) = number of cores missing
    # at least one member of U. Only upper bounds on D are queried.
    total={}
    for U in range(1,16):
        ls=[v for R,L in H.items() if R&U for v in L]
        with ITotalizer(lits=ls,ubound=amax+4,top_id=nv) as it:
            nv=max(nv,it.top_id)
            total[U]=list(it.rhs)
            for c in it.cnf.clauses: put(c)
    def le(U,b):
        return -total[U][b] if b<len(total[U]) else 1
    @lru_cache(None)
    def ws(i,U):
        return AND(edge(i,k) for k in bits(U))
    @lru_cache(None)
    def eligible(j,U,b):
        return OR(AND(ws(i,U) for i in t) for t in cb(pets[j],b))
    @lru_cache(None)
    def cert(U,t,j):
        W=U|t
        clique=AND(edge(i,k) for i,k in cb(list(bits(W)),2)
                   if (1<<i|1<<k)&t)
        js=range(len(pets)) if j==-1 else [j]
        return AND([clique,OR(AND([eligible(a,W,b),le(W,b+t.bit_count())])
                                 for a in js for b in range(len(pets[a])+1))])
    for R,h in H.items():
        if not h: continue
        for i in bits(R):
            put([-h[0]]+[cert(1<<i,t,-1) for t in range(16) if not t&R])
    for i,k in pairs:
        U=1<<i|1<<k
        put([edge(i,k)]+[cert(U,t,-1) for t in range(16) if not t&U])
    for j,a in enumerate(pets):
        for v in a:
            for i in range(4):
                U=1<<i
                put([edge(v,i)]+[AND([ws(v,t),cert(U,t,j)])
                                  for t in range(16) if not t&U])

    def witness(nb,s,added=None):
        n=len(nb)
        ALL=(1<<n)-1
        special=15 if added is None else 15|sum(1<<v for v in added)
        core=(ALL^((1<<m)-1))&~special
        A=[sum(1<<v for v in a)&~special for a in pets]
        ordinary=ALL^special
        sub=0
        cm={0:ALL}
        while True:
            if sub:
                v=sub&-sub
                cm[sub]=cm[sub-v]&nb[v.bit_length()-1]
            if sub==special: break
            sub=(sub-special)&special
        def path(pool):
            if pool.bit_count()<5: return
            def walk(last,left,q):
                if len(q)==5: return q
                for w in bits(nb[last]&left):
                    ans=walk(w,left^(1<<w),q+(w,))
                    if ans: return ans
            for w in bits(pool):
                ans=walk(w,pool^(1<<w),(w,))
                if ans: return ans
        for U,z in cm.items():
            C=core&z
            d=s-C.bit_count()
            if d>U.bit_count()+amax: continue
            possible=sum(1<<v for v in bits(U) if U&~(nb[v]|1<<v)==0)
            t=possible
            while True:
                k=d-t.bit_count()
                if 0<=k<=amax:
                    pool=(ordinary|U)&cm[t]&~C&~t
                    if k==0:
                        q=path(pool)
                        if q: return tuple(bits(C|t)),q
                    else:
                        for a in A:
                            elig=a&z
                            if elig.bit_count()<k: continue
                            b=0
                            for _ in range(k):
                                bit=elig&-elig
                                b|=bit
                                elig-=bit
                            q=path(pool&(core|U|a)&~b)
                            if q: return tuple(bits(C|t|b)),q
                if t==0: break
                t=(t-1)&possible

    stat=Counter()
    try:
        while monotonic()-start<seconds:
            solver.conf_budget(1800)
            ans=solver.solve_limited()
            if ans is None: continue
            if not ans: return "EXCLUDED",dict(stat)
            yes=set(z for z in solver.get_model() if z>0)
            h={R:sum(z in yes for z in ls) for R,ls in H.items()}
            rows=[R for R in H for _ in range(h[R])]
            s=len(rows)
            n=m+s
            nb=[0]*n
            def flip(i,j):
                nb[i]^=1<<j
                nb[j]^=1<<i
            for (i,j),z in E.items():
                if z in yes: flip(i,j)
            for a in pets:
                for i,j in cb(a,2): flip(i,j)
            for k,R in enumerate(rows):
                for i in range(m+k):
                    if i>=4 or not R>>i&1: flip(i,m+k)
            w=witness(nb,s)
            if w:
                c,q=w
                used=list(cb(c,2))+[(i,j) for i in c for j in q]+list(zip(q,q[1:]))
                kill={-E[e] for i,j in used if (e:=tuple(sorted((i,j)))) in E}
                put(list(kill)+[H[R][k] for R,k in h.items() if k<len(H[R])])
                stat['not free']+=1
                continue
            missing=[(i,j) for i,j in cb(range(n),2) if not nb[i]>>j&1]
            failed=None
            for i,j in missing:
                flip(i,j)
                w=witness(nb,s,(i,j))
                flip(i,j)
                if not w:
                    failed=(i,j)
                    break
            if failed is None:
                return ('COUNTEREXAMPLE',s,layout,rows,[e for e,z in E.items() if z in yes],
                        sum(x.bit_count() for x in nb)//2,s*(s-1)//2+s*m+(5*m+1)//6)
            # If even G+ij is free, the same addition still fails after
            # deleting optional edges and adding further deficient cores.
            put([v for v in E.values() if v not in yes]+
                [-H[R][k-1] for R,k in h.items() if k])
            stat['not saturated']+=1
        return "TIME",dict(stat)
    finally:
        solver.delete()

# Restore the module-level EncType binding inside atmost: run imports it
# locally in one branch, so supply it unconditionally in the closure.
import types
src = None
# The atmost closure reads the enclosing EncType before its branch import.
# Remove that redundant local import by reconstructing run from its source.
import inspect
try:
    src=inspect.getsource(run)
except OSError:
    pass
if src:
    exec(src.replace('        from pysat.card import EncType\n',''))
else:
    # Functions defined on stdin need not have linecache entries. atmost
    # then needs its captured EncType initialized on entry.
    import sys
    def init(frame,event,arg):
        if event=="call" and frame.f_code is run.__code__:
            frame.f_locals['EncType']=EncType
        return None
    sys.settrace(init)

layouts=[(1,),(2,),(3,),(4,),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),
         (1,1,1),(1,1,2),(1,1,3),(1,1,1,1),(1,1,1,2)]
layouts.extend(t for r in range(5,22) for t in [(1,)*r,(1,)*(r-1)+(2,)])
st=monotonic()
for t in layouts:
    left=270-(monotonic()-st)
    if left<3: break
    out=run(t,min(13,left))
    print(t,out,flush=True)
    if out[0]=="COUNTEREXAMPLE": break
```
