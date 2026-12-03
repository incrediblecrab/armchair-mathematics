```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def mask(it):
    return sum(1 << x for x in set(it))

def add(h,t):
    n=len(h)
    return tuple(a | (((t >> i) & 1) << n) for i,a in enumerate(h))+(t,)

cycle=tuple(mask(((i-1)%6,(i+1)%6)) for i in range(6))
def key(h,S):
    return sum(((h[i]>>j)&1)<<k for k,(i,j) in enumerate(comb(S,2)))

bad1={}
bad2=[{},{}]
paths=set()
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]):
        h[i]|=1<<j
        h[j]|=1<<i
    paths.add(key(h,range(6)))
    bad1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    bad2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
assert len(paths)==360

def groups(U,cols,S):
    a=[U]
    for i in S:
        a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a

@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n: return (0,)
    old=traces(tuple(a&((1<<(n-1))-1) for a in h[:-1]))
    tt=old+tuple(t|(1<<(n-1)) for t in old)
    U=(1<<len(tt))-1
    cols=[mask(i for i,t in enumerate(tt) if t>>j&1) for j in range(n)]
    for S in comb(range(n-1),4):
        S=S+(n-1,)
        bad=bad1.get(key(h,S))
        if bad:
            g=groups(U,cols,S)
            for a in bad: U &= ~g[a]
    return tuple(tt[i] for i in bits(U))

def solve(h,req,check_direct=False):
    n=len(h); T=traces(h); nt=len(T)
    U=(1<<nt)-1; full=(1<<(n+nt))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    allowed=[[U]*nt for _ in range(2)]
    for S in comb(range(n),4):
        k=key(h,S)
        if all(k not in b for b in bad2): continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in bad2[e].get(k,()): f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]): allowed[e][i]&=~v
    incompatible=[]
    for i in range(nt):
        incompatible.extend((j,i) for j in bits(((1<<i)-1)&~(allowed[0][i]|allowed[1][i])))
    if check_direct:
        for i,j in list(comb(range(nt),2))[::131]:
            for e in range(2):
                k=add(add(h,T[i]),T[j]|(e<<n))
                ok=not any(key(k,S+(n,n+1)) in paths for S in comb(range(n),4))
                assert ok==bool(allowed[e][i]>>j&1)
    pin=[h[j]|(1<<j)|(cols[j]<<n) for j in range(n)]
    R=pin+[t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,allowed[1]))]
    C=list(cwr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<j)) for j,a in enumerate(h)]
    M=[tuple({idx[tuple(sorted(d))] for d in product(*(nb[j] for j in c))}) for c in C]
    W=[full&~(pin[a]|pin[b]|pin[c]) for a,b,c in C]
    @lru_cache(maxsize=8192)
    def image(a):
        s=0
        for i in bits(a):
            s|=R[i]
            if s==full: break
        return s
    while True:
        pre=[image(a) for a in W]
        W2=[]
        for a,dd in zip(W,M):
            for d in dd:
                a &= pre[d]
                if not a: break
            W2.append(a)
        if W==W2: break
        W=W2
    image.cache_clear()
    req=[(idx[tuple(sorted(c))],r) for c,r in req]
    if not all(W) or any(not W[c]>>r&1 for c,r in req):
        return ("fixed-point exclusion",nt,len(incompatible))
    # A vertex of type i may occur only together with pairwise compatible types.
    # State variables are existential witnesses, not assertions about every
    # vertex of a type. Every real evasion relation projects to such a witness.
    top=nt
    def fresh():
        nonlocal top
        top+=1
        return top
    sv=[{r:fresh() for r in bits(a)} for a in W]
    with Solver(name="g4") as s:
        for i,j in incompatible: s.add_clause([-i-1,-j-1])
        for c,r in req: s.add_clause([sv[c][r]])
        for row in sv:
            s.add_clause(list(row.values()))
            for r,v in row.items():
                if r>=n: s.add_clause([-v,r-n+1])
        # Precompute shared "a reply exists after move d" clauses.
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:  # legal joint cop moves form a symmetric relation
                if c==d: continue
                for r,v in sv[c].items():
                    opts=W[d]&R[r]
                    w=aux.get(opts)
                    if w is None:
                        if opts.bit_count()==1:
                            w=row[opts.bit_length()-1]
                        else:
                            w=fresh()
                            s.add_clause([-w]+[row[j] for j in bits(opts)])
                        aux[opts]=w
                    s.add_clause([-v,w])
        if not s.solve():
            return ("incompatible evasion demands: UNSAT",nt,len(incompatible))
        model=set(v for v in s.get_model() if v>0)
        used=[t for i,t in enumerate(T) if i+1 in model]
        # Find a small exhaustive split on the reply to a legal move.
        # Test all small candidate replies individually against the whole CNF.
        demands={(d,R[r]&W[d]) for c,r in req for d in M[c]}
        demands.update(enumerate(W))
        demands=sorted((a.bit_count(),c,a) for c,a in demands if not a&((1<<n)-1))
        best=None
        for size,c,a in demands:
            if size>6: break
            opt=[T[j-n] for j in bits(a) if s.solve(assumptions=[sv[c][j]])]
            val=(len(opt),C[c],tuple(opt))
            if best is None or val<best: best=val
            if len(opt)==1: break
        return ("SAT relaxation",nt,len(incompatible),len(used),best)

t0=monotonic()
root=((1,2,3),5); ev=((0,2,4),6); od=((1,3,5),7)
for x,y in [(34,5),(34,21),(42,0),(42,5),(42,21)]:
    h=add(add(cycle,x),64+y)
    req=[root,ev,od]
    ans=solve(h,req,True)
    print("xy",x,y,ans,"seconds",round(monotonic()-t0,2),flush=True)
    if ans[0]=="SAT relaxation" and ans[-1]:
        _,c,opts=ans[-1]
        for t in opts[:2]:
            if monotonic()-t0>235: break
            print("  pin",t,"at",c,solve(add(h,t),req+[(c,8)]),
                  "seconds",round(monotonic()-t0,2),flush=True)
    if monotonic()-t0>245: break
```
