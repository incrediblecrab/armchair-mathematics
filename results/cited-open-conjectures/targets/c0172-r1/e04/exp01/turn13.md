```python
from itertools import combinations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
C = range(4)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

# The four failed stronger-strategy words from turn 12 all have the same
# unmarked disk up to dihedral symmetry: four rim vertices span arcs of
# 3,3,6,6 inner-cycle edges. Test ALL markings on its actual 40 faces.
def wheel_disk(gaps):
    k,r = sum(gaps),len(gaps)
    h = k
    F = [(h,i,(i+1)%k) for i in range(k)]
    off = 0
    for j,g in enumerate(gaps):
        z = k+1+j
        F.append((off%k,k+1+(j-1)%r,z))
        F.extend((i%k,(i+1)%k,z) for i in range(off,off+g))
        off += g
    n = k+r+1
    N = [set() for _ in range(n)]
    for f in F:
        for u,v in combinations(f,2):
            N[u].add(v); N[v].add(u)
    return F,N

def exact_cover(gaps):
    F,N = wheel_disk(gaps)
    n,h = len(N),len(F)
    U,H = (1<<n)-1,(1<<h)-1
    inc = [sum(1<<i for i,f in enumerate(F) if v in f) for v in range(n)]
    X = [tuple(range(4*v+1,4*v+5)) for v in range(n)]
    good = [4*n+1+v for v in range(n)]
    rainbow = [5*n+1+i for i in range(h)]
    clauses = list(X)+[(X[0][0],),(-X[1][2],),(-X[1][3],),(-X[2][3],)]
    for v in range(n):
        for c,d in combinations(C,2):
            clauses.append((-X[v][c],-X[v][d]))
            clauses.append([-good[v]]+[X[u][j] for u in N[v] for j in (c,d)])
    for i,f in enumerate(F):
        for u,v in combinations(f,2):
            for c in C: clauses.append((-rainbow[i],-X[u][c],-X[v][c]))
    with Minisat22(bootstrap_with=clauses) as s, Minisat22() as left:
        def fit(r,g):
            if not s.solve(assumptions=[rainbow[i] for i in bits(r)]+[good[v] for v in bits(g)]):
                return None
            m = s.get_model()
            col = [next(c for c,z in enumerate(xs) if m[z-1]>0) for xs in X]
            R = sum(1<<i for i,f in enumerate(F) if len({col[v] for v in f})==3)
            G = sum(1<<v for v,q in enumerate(N) if len({col[u] for u in q})>=3)
            assert R&r==r and G&g==g
            return col,R,G

        M = count = 0
        while True:
            need = sum(1<<v for v in range(n) if not inc[v]&M)
            w = fit(H,need)
            if w is None:
                w = fit(M,U)
                if w is None and need!=U: w = fit(M,need)
                if w is None:
                    print("CANDIDATE",dict(gaps=gaps,faces=F,marked=[F[i] for i in bits(M)]),
                          flush=True)
                    raise SystemExit
                for i in list(bits(H^w[1])):
                    if not w[1] & (1<<i):
                        t = fit(w[1]|1<<i,w[2])
                        if t is not None: w=t
            for v in list(bits(U^w[2])):
                if not w[2] & (1<<v):
                    t = fit(w[1],w[2]|1<<v)
                    if t is not None: w=t
            col,R,G = w
            P = M
            for i in bits(M):
                q = P ^ (1<<i)
                if all(inc[v]&q for v in bits(U^G)): P=q
            assert P&M==P and M&R==M
            seen = [{col[u] for u in q} for q in N]
            for i in bits(P):
                z, = set(C)-{col[u] for u in F[i]}
                for u in F[i]: seen[u].add(z)
            assert all(len(q)>=3 for q in seen)
            count += 1
            if count<=3: print("interval",count,"P",hex(P),"R",hex(R),"base colors",col)
            left.add_clause([-(i+1) for i in bits(P)]+[i+1 for i in bits(H^R)])
            if not left.solve(): return n,h,count
            M = sum(1<<(z-1) for z in left.get_model() if z>0)

gaps=(3,3,6,6)
n,h,k=exact_cover(gaps)
print("failed-word disk: base vertices, faces, certified mask instances, intervals",n,h,1<<h,k,
      flush=True)

# For arbitrary longer wheel cores, compress each inner-cycle arc incident
# to a single rim vertex. Hubs h,z (central and rim) are nonadjacent.
# A letter t in 0..3 independently marks hxy (bit 0) and zxy (bit 1)
# on one inner-cycle edge xy. Only h,z and the two arc endpoints survive.
def packed(H,Z,A,B):
    return cap[H] | cap[Z]<<4 | cap[A]<<8 | cap[B]<<12

def maximal(ss):
    top=[]
    for s in sorted(ss,key=lambda a:(-a.bit_count(),a)):
        if not any(t&s==s for t in top): top.append(s)
    return tuple(sorted(top))

def norm(rows):
    return tuple((key,maximal(ss)) for key,ss in sorted(rows.items()) if ss)

def one(t):
    out={}
    for z,a,b in product((3,0),C,C):
        if t&1 and len({3,a,b})!=3 or t&2 and len({z,a,b})!=3: continue
        H=Z=(1<<a)|(1<<b)
        A=8|(1<<z)|(1<<b)
        B=8|(1<<z)|(1<<a)
        if t&1: H=A=B=15
        if t&2: Z=A=B=15
        out[z,a,b]={packed(H,Z,A,B)}
    return norm(out)

letters=tuple(one(t) for t in range(4))
ld=[dict(T) for T in letters]

@lru_cache(None)
def append(T,t):
    out={}
    for (z,a,x),ss in T:
        for b in C:
            for q in ld[t].get((z,x,b),()):
                for p in ss:
                    if cap[(p>>12)|((q>>8)&15)]!=15: continue
                    s=packed((p|q)&15,((p|q)>>4)&15,(p>>8)&15,q>>12)
                    out.setdefault((z,a,b),set()).add(s)
    return norm(out)

@lru_cache(None)
def covers(T,S):
    A=dict(T)
    return all(all(any(x&y==y for x in A.get(k,())) for y in ss) for k,ss in S)

@lru_cache(None)
def word(w):
    return letters[w[0]] if len(w)==1 else append(word(w[:-1]),w[-1])

# Independent check: enumerate ordinary graph colorings INCLUDING all
# choices of center colors and compare maximal four-terminal profiles.
def direct(w):
    L=len(w)
    fs=[(hub,2+i,3+i) for i in range(L) for hub in (0,1)]
    marked=[f for j,f in enumerate(fs) if w[j//2] & (1<<(j%2))]
    n=L+3
    N=[set() for _ in range(n+len(marked))]
    for f in fs:
        for u,v in combinations(f,2): N[u].add(v); N[v].add(u)
    for i,f in enumerate(marked,n):
        for v in f: N[i].add(v); N[v].add(i)
    out={}
    for z in (0,3):
        for arc in product(C,repeat=L+1):
            base=(3,z)+arc
            if any(len({base[u] for u in f})!=3 for f in marked): continue
            for extra in product(C,repeat=len(marked)):
                c=base+extra
                masks=[sum(1<<j for j in {c[u] for u in q}) for q in N[:n]]
                if all(cap[x]==15 for x in masks[3:-1]):
                    out.setdefault((z,arc[0],arc[-1]),set()).add(
                        packed(masks[0],masks[1],masks[2],masks[-1]))
    return norm(out)
for L in (1,2):
    for w in product(range(4),repeat=L): assert direct(w)==word(w),w
print("independent local graph row checks",20,flush=True)

B=[]
def offer(w):
    T=word(w)
    if any(covers(T,word(v)) for v in B): return
    B[:]=[v for v in B if not covers(word(v),T)]
    B.append(w)
for w in product(range(4),repeat=2): offer(w)
done=set()
for rnd in range(100):
    old=set(B)
    for w in tuple(B):
        if w in done: continue
        for t in range(4): offer(w+(t,))
        done.add(w)
    if set(B)==old: break
    if monotonic()-start>235:
        print("partial arc reduction",len(B),flush=True)
        raise SystemExit
else:
    raise RuntimeError("no closure reached")
for w in list(product(range(4),repeat=2))+[u+(t,) for u in B for t in range(4)]:
    assert any(covers(word(w),word(v)) for v in B)
print("double-fan representatives (word, maximal profiles)",
      [("".join(map(str,w)),sum(len(ss) for k,ss in word(w))) for w in B])
print("verified seed and append cases",16,4*len(B),"maximum representative length",
      max(map(len,B)),"seconds",round(monotonic()-start,2))
```
