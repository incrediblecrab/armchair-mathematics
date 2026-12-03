```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(v%(1<<(n-1)) for v in h[:-1]))
    T=old+tuple(v|(1<<(n-1)) for v in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,);bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def build(h,req,s,top):
    n=len(h);T=traces(h);nt=len(T);U=(1<<nt)-1
    def var():top[0]+=1;return top[0]
    tv=[var() for t in T]
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if all(k not in b for b in b2):continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()):f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]):ok[e][i]&=~v
    for i in range(nt):
        for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):s.add_clause([-tv[i],-tv[j]])
    R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
    C=list(cr(range(n),3));idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
    M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
    full=(1<<(n+nt))-1; W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    for j,c in enumerate(C):
        if len(set(c))<3:continue
        A=mask(c)
        if any(h[i]&A for i in c):continue
        L=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<v)] for v in c]
        for B in product(*L):
            b=mask(B)
            if any(h[i]&b for i in B):continue
            W[j]&=~mask(r for r in bits(W[j]) if ((h[r] if r<n else T[r-n])&b).bit_count()==2)
    sv=[{r:var() for r in bits(w)} for w in W]
    for c,r in req:
        j=idx[c];s.add_clause([sv[j][r]] if r in sv[j] else [])
    for row in sv:
        s.add_clause(list(row.values()))
        for r,v in row.items():
            if r>=n:s.add_clause([-v,tv[r-n]])
    for d,row in enumerate(sv):
        aux={}
        for c in M[d]:
            if c==d:continue
            for r,v in sv[c].items():
                a=W[d]&R[r]
                if a not in aux:
                    if a.bit_count()==1:aux[a]=row[a.bit_length()-1]
                    else:
                        aux[a]=var();s.add_clause([-aux[a]]+[row[z] for z in bits(a)])
                s.add_clause([-v,aux[a]])
    return T,tv,ok,cols

def run(y,z,rootlo,rootanti):
    st=monotonic();h=add(add(add(cycle,42),64+y),z);n=len(h)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7),((0,1,6) if y==0 else (0,2,3),8)]
    with Solver(name='cadical195') as s:
        top=[0];T,tv,ok,cols=build(h,req,s,top);U=(1<<len(T))-1
        totals={}
        def total(a):
            if a not in totals:
                with ITotalizer(lits=[tv[i] for i in bits(a)],ubound=40,top_id=top[0]) as tot:
                    top[0]=max(top[0],tot.top_id)
                    for cl in tot.cnf.clauses:s.add_clause(cl)
                    totals[a]=tuple(tot.rhs)
            return totals[a]
        def cap(a,b):
            if b<0:return [impossible]
            if b>=a.bit_count():return []
            return [-total(a)[b]]
        top[0]+=1;impossible=top[0];s.add_clause([-impossible])
        deg=[a.bit_count() for a in h]
        # All pair guards jointly miss at least four actual vertices; hence
        # at most K-4 vertices of the whole graph are in their closed union.
        # For a selected exterior representative also count all types forced
        # adjacent or forced nonadjacent to it, excluding its own type.
        maxK=38; certified=0
        for K in range(29,maxK+1):
            if monotonic()-st>72:break
            extra=[]; known=set(); tested=[]
            for d in range(rootlo,K-rootanti):
                # Root 0 was chosen as a minimum-degree vertex; every vertex
                # has at most K-16 neighbors by the turn-15 global profile.
                if monotonic()-st>72:break
                ass=cap(U,K-n)
                for i in range(n):
                    ass+=cap(cols[i],(d if i==0 else K-16)-deg[i])
                    ass+=cap(U^cols[i],K-1-d-(n-1-deg[i]))
                for i,j in cb(range(n),2):
                    pinned=(h[i]|h[j]|1<<i|1<<j).bit_count()
                    ass+=cap(cols[i]|cols[j],K-4-pinned)
                rounds=0
                while monotonic()-st<72:
                    s.conf_budget(4200)
                    ans=s.solve_limited(assumptions=ass+extra)
                    if ans is not True:break
                    pos={v for v in s.get_model() if v>0}
                    selected=mask(i for i,v in enumerate(tv) if v in pos)
                    fresh=[]
                    for i in bits(selected):
                        I=U^(1<<i);t=T[i]
                        for A,b in [(I&~ok[0][i],K-16-t.bit_count()),
                                    (I&~ok[1][i],K-1-d-(n-t.bit_count()))]:
                            if (A&selected).bit_count()<=b:continue
                            f=(i,A,b)
                            if f not in known:
                                known.add(f);top[0]+=1;g=top[0]
                                for l in cap(A,b):s.add_clause([-g,-tv[i],l])
                                fresh.append(g)
                    if not fresh:break
                    # Nonneighbor caps depend on d; this loop takes d in
                    # increasing order so earlier constraints remain valid.
                    extra.extend(fresh);rounds+=1
                tested.append((d,ans,rounds))
                if ans is not False:break
            want=list(range(rootlo,K-rootanti))
            complete=[a for a,r,k in tested]==want and all(r is False for a,r,k in tested)
            print("branch",y,z,"order <=",K,"degree tests",tested,"excluded",complete,
                  "time",round(monotonic()-st,2),flush=True)
            if not complete:break
            certified=K
        print("FINAL minimum-degree-root case",y,z,"excluded through",certified,flush=True)

for args in [(0,164,11,16),(21,178,15,15),(21,242,14,15)]:run(*args)
```
