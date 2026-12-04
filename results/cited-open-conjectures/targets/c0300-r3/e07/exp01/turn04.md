```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from fractions import Fraction
from math import lcm
from time import monotonic
import base64, zlib, warnings
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")
start = monotonic()

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((v,u) for v,row in enumerate(A) for u in range(v) if row>>u&1)
    return G

def adj(G):
    return tuple(sum(1<<u for u in G[v]) for v in range(len(G)))

def g6(A):
    return nx.to_graph6_bytes(graph(A),header=False).strip().decode()

def unpack(s):
    return [adj(nx.from_graph6_bytes(t)) for t in
            zlib.decompress(base64.b85decode(s)).splitlines()]

def pack(L):
    return base64.b85encode(zlib.compress("\n".join(map(g6,L)).encode(),9)).decode()

def join(A,B):
    return A + tuple(x<<len(A) for x in B)

def add(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def indep(A):
    @cache
    def a(s):
        if not s:
            return 0
        b = s & -s
        t = s ^ b
        return max(a(t),1+a(t & ~A[b.bit_length()-1]))
    return a

class Bank:
    def __init__(self):
        self.b = defaultdict(list)
        self.L = []
        self.seen = set()
    def insert(self,A):
        if A in self.seen:
            return False
        self.seen.add(A)
        G = graph(A)
        k = nx.weisfeiler_lehman_graph_hash(G,iterations=4)
        if any(nx.is_isomorphic(G,H) for H in self.b[k]):
            return False
        if not nx.check_planarity(G)[0]:
            return False
        self.b[k].append(G)
        self.L.append(A)
        return True

def possible(n,k,D):
    if n==1:
        return (k,D)==(1,3)
    return (n>=2 and 3*n<=8*k and 1<=k<n and 1<=D<=n+2
            and (3*n-D)%2==0 and (n==2 or D>=8-n))

# Exact catalog of connected noncubic residuals by (order, alpha, deficit).
# Every residual component has positive deficit: at least one edge from it
# leads back to the deleted star. Do not assume its minimum degree is two.
@cache
def parts(n,k,D,p,lo=(1,0,0)):
    if n==0:
        return ((),) if (k,D)==(0,0) else ()
    if p<=0 or D<=0 or 3*n>8*k:
        return ()
    out = []
    for m in range(lo[0],n+1):
        for h in range((3*m+7)//8,k+1):
            for d in range(1,min(D,m+2)+1):
                key = (m,h,d)
                if key>=lo and possible(*key):
                    for tail in parts(n-m,k-h,D-d,p-1,key):
                        out.append((key,)+tail)
    return tuple(out)

def assemblies(keys,prev=-1):
    if not keys:
        yield ()
        return
    for i,A in enumerate(cat(*keys[0])):
        if i<prev:
            continue
        same = len(keys)>1 and keys[1]==keys[0]
        for B in assemblies(keys[1:],i if same else -1):
            yield join(A,B)

@cache
def cat(n,k,D):
    if not possible(n,k,D):
        return ()
    if n==1:
        return ((0,),)
    if n==2:
        return ((2,1),) if (k,D)==(1,4) else ()
    bank = Bank()
    for d in (1,2):
        m = n-1-d
        if m<=0:
            if (n,k,D)==(3,2,5):
                bank.insert((2,5,2))
            continue
        for e in range(max(1,d*(d-1)),2*d+1):
            Dr = D-3-d+2*e
            for h in ({k-1} if d==1 else {k-1,k-2}):
                for P in parts(m,h,Dr,e):
                    for R in assemblies(P):
                        deg = [x.bit_count() for x in R]
                        if sum(max(0,d-t) for t in deg)>e:
                            continue
                        ports = [v for v in range(m) if deg[v]<3]
                        comps = []
                        off = 0
                        for z,_,_ in P:
                            comps.append(((1<<z)-1)<<off)
                            off += z
                        subsets = {t:[(vs,sum(1<<v for v in vs)) for vs in combinations(ports,t)
                                       if t!=2 or not (R[vs[0]]>>vs[1]&1)] for t in (1,2)}
                        allv = (1<<m)-1
                        a = indep(R)
                        for t in (1,2):
                            if d==1 and t!=e or d==2 and not 1<=e-t<=t:
                                continue
                            for X,x in subsets[t]:
                                for Y,y in ([((),0)] if d==1 else subsets[e-t]):
                                    if d==2 and t==e-t and x>y:
                                        continue
                                    sites = x|y
                                    if any(not (s & sites) for s in comps):
                                        continue
                                    if any(not d<=deg[i]+((x>>i)&1)+((y>>i)&1)<=3
                                           for i in ports):
                                        continue
                                    if d==2 and max(1+h,2+a(allv & ~sites))!=k:
                                        continue
                                    H = list(R)+(d+1)*[0]
                                    for j,Z in enumerate([X] if d==1 else [X,Y],1):
                                        add(H,m,m+j)
                                        for i in Z:
                                            add(H,m+j,i)
                                    bank.insert(tuple(H))
                        a.cache_clear()
    return tuple(bank.L)

C16 = unpack("c-mFWI|_g>5QO1AmzvpCi4ejVJb>8QdjG}+AHgZ6_=``+kjn&-79+9B_N22qijWC|BVO=cmtUQ4VZ<vmv#%1}ZAmSJ3Wb12*!%(t3nJ4")
def deficit(A):
    return sum(3-x.bit_count() for x in A)

def verify_catalog(L,n,k,d):
    for A in L:
        G = graph(A)
        f = indep(A)
        assert len(A)==n and deficit(A)==d and max(map(int.bit_count,A))<=3
        assert f((1<<n)-1)==k and nx.is_connected(G)
        assert not any(nx.triangles(G).values()) and nx.check_planarity(G)[0]
        f.cache_clear()

def pairings(L):
    if not L:
        yield ()
    else:
        for i in range(1,len(L)):
            for rest in pairings(L[1:i]+L[i+1:]):
                yield ((L[0],L[i]),)+rest

def complete(R):
    stubs = [i for i,x in enumerate(R) for _ in range(3-x.bit_count())]
    assert len(R)==28 and len(stubs)==6
    f = indep(R)
    full = (1<<28)-1
    assert f(full)==11
    seen = set()
    for pairs in pairings(stubs):
        pairs = tuple(sorted(tuple(sorted(p)) for p in pairs))
        if pairs in seen:
            continue
        seen.add(pairs)
        if any(i==j or R[i]>>j&1 for i,j in pairs):
            continue
        sites = [(1<<i)|(1<<j) for i,j in pairs]
        # With center omitted, the three leaves may be chosen independently.
        if any(f(full & ~(a|b))>10 for a,b in combinations(sites,2)):
            continue
        if f(full & ~(sites[0]|sites[1]|sites[2]))>9:
            continue
        A = list(R)+[0]*4
        for j,p in enumerate(pairs,29):
            add(A,28,j)
            for i in p:
                add(A,j,i)
        yield tuple(A)
    f.cache_clear()

def all_max(A):
    best = indep(A)
    full = (1<<32)-1
    assert best(full)==12
    def rec(s,m):
        if s==0:
            yield m
            return
        b = s & -s
        t = s ^ b
        u = t & ~A[b.bit_length()-1]
        if best(t)==best(s):
            yield from rec(t,m)
        if 1+best(u)==best(s):
            yield from rec(u,m|b)
    out = list(rec(full,0))
    best.cache_clear()
    return out

def separator(A,w):
    @cache
    def mw(s):
        if not s:
            return 0
        b = s & -s
        t,i = s^b,b.bit_length()-1
        return max(mw(t),w[i]+mw(t & ~A[i]))
    aw = mw((1<<32)-1)
    mw.cache_clear()
    if min(w)>=0 and 8*aw<3*sum(w):
        print("COUNTEREXAMPLE graph6",g6(A),"integer weights",w,
              "alpha_w",aw,"strict comparison",8*aw,3*sum(w),flush=True)
        return True
    return False

def test(A):
    assert all(x.bit_count()==3 for x in A)
    G = graph(A)
    assert nx.is_connected(G) and nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    ms = all_max(A)
    M = ((np.asarray(ms,dtype=np.uint64)[None,:] >>
          np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows = [int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as s:
        for i,j in combinations(range(32),2):
            c = rows[i]&rows[j]
            if c:
                for k in range(j+1,32):
                    if c&rows[k]:
                        s.add_clause([~i,~j,~k])
        if s.solve():
            T = [x-1 for x in s.get_model() if 1<=x<=32][:6]
            assert separator(A,[4+int(v in T) for v in range(32)])
            return
    order = np.random.default_rng(32).permutation(len(ms))
    for k in sorted({min(len(ms),i) for i in (160,640,len(ms))}):
        js = order[:k]
        B = M[:,js]
        lp = linprog(np.zeros(k),A_eq=B,b_eq=[3/8]*32,method="highs-ds")
        if lp.status==2:
            continue
        assert lp.success
        ix = np.flatnonzero(lp.x>1e-10)
        C = B[:,ix]
        p = [Fraction(float(lp.x[i])).limit_denominator(10**8) for i in ix]
        def good():
            return (min(p)>=0 and sum(p)==1 and
                    all(sum(z for z,b in zip(p,r) if b)==Fraction(3,8) for r in C))
        if not good():
            import sympy as sp
            x,free = sp.Matrix(C.tolist()).gauss_jordan_solve(sp.Matrix([sp.Rational(3,8)]*32))
            assert not free.rows
            p = [Fraction(int(z.p),int(z.q)) for z in x]
        assert good()
        return len(ms),[(ms[js[i]],z) for i,z in zip(ix,p)]
    lp = linprog([0]*32+[1],A_ub=np.column_stack([M.T,-np.ones(len(ms))]),
                 b_ub=np.zeros(len(ms)),A_eq=[[1]*32+[0]],b_eq=[1],
                 bounds=[(-1,1)]*32+[(None,None)],method="highs-ds")
    assert lp.success
    for d in (10**5,10**8,10**12):
        w = [round(d*z) for z in lp.x[:32]]
        K = 1+2*sum(map(abs,w))
        if separator(A,[K+y for y in w]):
            return
    raise ArithmeticError(g6(A))

bank = Bank()
for n,k,m,h,ds in [(12,5,16,6,[2,4]),(13,5,15,6,[3]),(10,4,18,7,[2,4])]:
    if monotonic()-start>175:
        break
    for d in ds:
        L = cat(n,k,d)
        R = ([A for A in C16 if deficit(A)==6-d] if m==16 else cat(m,h,6-d))
        verify_catalog(L,n,k,d)
        verify_catalog(R,m,h,6-d)
        before = len(bank.L)
        raw = 0
        for A in L:
            for B in R:
                for H in complete(join(A,B)):
                    raw += 1
                    bank.insert(H)
        print("split",n,m,"deficits",d,6-d,"catalog sizes",len(L),len(R),
              "tight pairings before planarity/iso",raw,"new cubic hosts",len(bank.L)-before,
              "seconds",round(monotonic()-start,1),flush=True)
        if len(L)<=80:
            print("catalog",n,k,d,pack(L),flush=True)
        if m!=16 and len(R)<=80:
            print("catalog",m,h,6-d,pack(R),flush=True)
print("distinct cubic hosts",len(bank.L),"packed graph6",pack(bank.L),flush=True)
sizes = []
for i,A in enumerate(bank.L):
    ans = test(A)
    if ans is None:
        break
    cnt,cert = ans
    sizes.append(cnt)
    if i==0:
        d = lcm(*(p.denominator for _,p in cert))
        print("exact example",g6(A),"denominator",d,"masks and numerators",
              [(f"{m:08x}",int(d*p)) for m,p in cert],flush=True)
print("six-mark screen passed and rational balance certified",len(sizes),
      "12-set count distribution",dict(Counter(sizes)),flush=True)
```
