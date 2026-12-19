```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from fractions import Fraction
from hashlib import sha256
from math import lcm
import base64, zlib, warnings
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")

def unpack(s):
    return [nx.from_graph6_bytes(t) for t in zlib.decompress(base64.b85decode(s)).splitlines()]

known = unpack("c-pO%OKyWO5Qg`?)NhAGLxm!TW<htepi+DP6LcPihEN9w#Y&Ke8GoLa4gZYPjQ|Bi96<7yUjXn9Bzdo*&06?W218b;$_z~~$sW!4#w%#dP(o9Jrb?)6AJl{eA5@tTlu3wD1d%Q>iw=!qb_4y=N4pIT&p==0>G$){WKi5g5qspNl{sA$N}*mT+!l(TEY!NC{;Kazx6MuUS*$mq={~3YIDAIfSEy=exuq82=bSp@K<k`Vh5tXaT&M-K=&6WDob;V3uG!5ra&As<criQ*Dj<)KX@!l}X2WZtG^q3R0Gb?%ZD>0~KewROo`%^|9;%?t$h0H;wxRBXbkyr2iuJXht_|C%K|WsAo6?*y*Icg~PYtOusd%-{E<vdX#RNqGDlM?z)7{YNb7G{<&w)cFzxilnjqj0E-_6i4LsRVeMV>C8<(xA1Lzm$@sgn(A!|%@roaOqsz;EZ6rfXw{h76@j=r41UFUk")
known += unpack("c-p0qu?oX53`F<-)X6BIh79i3A%n&Y9sB>#vzoLG4k4+r1(tn0-^m|3W$lpRf|M;`f<hF$fq`cvcmm6#!;K{@H?|!m6d<&55a`8EK`}$Gn^1{&I}2T$+P2eDNQ91UPJJH60jFgf%tCAMvI=xq>^Q&5RQ1(NX{ZHi6*R2s-_Sz3S5V!Z>GAl#GyTRN+v2aFpZL!<XnuDq=nKJ6<MR")
known += [nx.from_graph6_bytes(b"_hCGKE?O?@_AG@C???W?G??K?GO??O?AC??C???_???_??DA??O?G?G???AOG??@?_??????GWA??A????GS")]

def adj(g):
    return tuple(sum(1 << j for j in g[i]) for i in range(len(g)))

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

class Bank:
    def __init__(self):
        self.items = []
        self.buckets = defaultdict(list)
    def insert(self,g):
        k = nx.weisfeiler_lehman_graph_hash(g,iterations=5)
        for i in self.buckets[k]:
            if nx.is_isomorphic(self.items[i],g):
                return i,False
        i = len(self.items)
        self.items.append(g)
        self.buckets[k].append(i)
        return i,True

def oracle(A,w=None):
    if w is None:
        w = [1]*len(A)
    @cache
    def f(s):
        if not s:
            return 0
        b = s & -s
        t,i = s^b,b.bit_length()-1
        return max(f(t),w[i]+f(t & ~A[i]))
    return f

def maxsets(A,f):
    def rec(s,m):
        if not s:
            yield m
            return
        b = s & -s
        t = s^b
        z = t & ~A[b.bit_length()-1]
        if f(s)==f(t):
            yield from rec(t,m)
        if f(s)==1+f(z):
            yield from rec(z,m|b)
    return list(rec((1<<len(A))-1,0))

def maximal(g):
    for u,v in combinations([i for i in g if g.degree(i)<3],2):
        if g.has_edge(u,v) or g[u].keys() & g[v].keys():
            continue
        h = g.copy()
        h.add_edge(u,v)
        if nx.check_planarity(h)[0]:
            return False
    return True

# Cross-check the star-deletion route using MORE residuals than the 63
# exposed by the maximal hosts: include every minimum-degree deletion
# of every host in their connected tight downward closure.
closure = Bank()
for g in known:
    assert closure.insert(g)[1]
for g in closure.items:
    for u,v in g.edges():
        if min(g.degree(u),g.degree(v))<3:
            continue
        h=g.copy()
        h.remove_edge(u,v)
        if not nx.is_connected(h):
            continue
        A=adj(h)
        f=oracle(A)
        ok=f(((1<<32)-1) & ~(A[u]|A[v]|(1<<u)|(1<<v)))<=10
        f.cache_clear()
        if ok:
            closure.insert(h)
Rbank=Bank()
for g in closure.items:
    d=min(dict(g.degree()).values())
    for i in g:
        if g.degree(i)==d:
            r=g.subgraph(set(g)-{i}-set(g[i])).copy()
            Rbank.insert(nx.convert_node_labels_to_integers(r,ordering="sorted"))
print("input hosts",len(known),"downward closure",len(closure.items),
      "residuals by component orders",
      dict(Counter(tuple(sorted(map(len,nx.connected_components(r)))) for r in Rbank.items)),flush=True)

def pairs(stubs):
    if not stubs:
        yield ()
    else:
        for i in range(1,len(stubs)):
            for rem in pairs(stubs[1:i]+stubs[i+1:]):
                yield ((stubs[0],stubs[i]),)+rem

def attachments(r):
    n=len(r)
    A=adj(r)
    deg=[b.bit_count() for b in A]
    f=oracle(A)
    V=(1<<n)-1
    assert f(V)==11
    ports=[v for v in r if deg[v]<3]
    if n==28:
        stubs=[v for v in ports for _ in range(3-deg[v])]
        assert len(stubs)==6
        pp={tuple(sorted(tuple(sorted(e)) for e in p)) for p in pairs(stubs)}
        for p in pp:
            if any(u==v or r.has_edge(u,v) for u,v in p):
                continue
            M=[(1<<u)|(1<<v) for u,v in p]
            if f(V & ~(M[0]|M[1]|M[2]))<=9 and all(f(V & ~(x|y))<=10 for x,y in combinations(M,2)):
                yield p
    else:
        assert n==29
        # Both leaves of the restored path must miss an 11-set jointly
        # in order to produce a 13-set. Precompute this avoidance test
        # for each union of <=4 residual sites, not per attachment.
        components=[sum(1<<i for i in c) for c in nx.connected_components(r)]
        must=sum(1<<i for i in ports if deg[i]<2)
        twice=sum(1<<i for i in ports if deg[i]==0)
        once=sum(1<<i for i in ports if deg[i]==2)
        choices=[((v,),1<<v) for v in ports]
        choices += [((u,v),(1<<u)|(1<<v)) for u,v in combinations(ports,2) if not r.has_edge(u,v)]
        @cache
        def hits(z):
            return z.bit_count()>=3 and all(c&z for c in components) and f(V & ~z)<=10
        for (X,x),(Y,y) in combinations(choices,2):
            z=x|y
            if (once&x&y) or (must&~z) or (twice&~(x&y)) or not hits(z):
                continue
            yield X,Y
        hits.cache_clear()
    f.cache_clear()

gen=Bank()
raw=Counter()
for r in Rbank.items:
    n=len(r)
    for sets in attachments(r):
        g=r.copy()
        for i,Z in enumerate(sets,n+1):
            g.add_edge(n,i)
            g.add_edges_from((i,j) for j in Z)
        if nx.check_planarity(g)[0]:
            raw[n]+=1
            gen.insert(g)
maxhosts=[g for g in gen.items if maximal(g)]
print("legal labeled reconstructions",dict(raw),"all reconstructed types",len(gen.items),
      "edge-maximal",len(maxhosts),"by edges",dict(sorted(Counter(g.number_of_edges() for g in maxhosts).items())),
      flush=True)
missing=[]
for g in gen.items:
    if closure.insert(g)[1]:
        missing.append(g6(g))
print("reconstructed hosts not already in original downward closure",missing,flush=True)

def balance(g):
    # Solve the LP with every maximum-set column, not a sampled subset
    # or a prescribed denominator. Check both primal and dual candidates
    # by exact arithmetic independently of the numerical LP solver.
    A=adj(g); V=(1<<32)-1; f=oracle(A)
    assert nx.is_connected(g) and max(dict(g.degree()).values())==3
    assert not any(nx.triangles(g).values()) and f(V)==12
    ms=maxsets(A,f);f.cache_clear()
    M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows=[int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    def separate(w):
        aw=oracle(A,w)(V)
        assert min(w)>=0 and 8*aw<3*sum(w)
        raise SystemExit(("COUNTEREXAMPLE",g6(g),w,aw,8*aw,3*sum(w)))
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as sol:
        for i,j in combinations(range(32),2):
            c=rows[i]&rows[j]
            if c:
                for k in range(j+1,32):
                    if c&rows[k]:
                        sol.add_clause([~i,~j,~k])
        if sol.solve():
            t=[a-1 for a in sol.get_model() if 1<=a<=32][:6]
            separate([4+int(i in t) for i in g])
    lp=linprog(np.zeros(len(ms)),A_eq=M,b_eq=[3/8]*32,method="highs-ds")
    if not lp.success:
        assert lp.status==2
        dual=linprog([0]*32+[1],A_ub=np.column_stack([M.T,-np.ones(len(ms))]),
                     b_ub=np.zeros(len(ms)),A_eq=[[1]*32+[0]],b_eq=[1],
                     bounds=[(-1,1)]*32+[(None,None)],method="highs-ds")
        assert dual.success
        w=[round(float(t)*10**12) for t in dual.x[:32]]
        K=1+2*sum(map(abs,w))
        separate([a+K for a in w])
    ix=np.flatnonzero(lp.x>1e-10)
    p=[Fraction(float(lp.x[i])).limit_denominator(10**8) for i in ix]
    C=M[:,ix]
    def good():
        d=lcm(*(x.denominator for x in p))
        a=[int(d*x) for x in p]
        return min(a)>=0 and sum(a)==d and all(8*sum(t for t,b in zip(a,r) if b)==3*d for r in C)
    if not good():
        import sympy as sp
        x,free=sp.Matrix(C.tolist()).gauss_jordan_solve(sp.Matrix([sp.Rational(3,8)]*32))
        assert not free.rows
        p=[Fraction(int(t.p),int(t.q)) for t in x]
    assert good()
    # Test the tempting but generally invalid uniform-all-maximum-sets
    # rule separately; it is not the fractional-coloring feasibility LP.
    uniform=bool((8*M.sum(axis=1)==3*len(ms)).all())
    line=g6(g)+" "+",".join(f"{ms[i]:08x}:{z}" for i,z in zip(ix,p))
    return uniform,len(ms),len(ix),line

records=[];unif=Counter();sizes=[];supports=[]
for g in maxhosts:
    u,n,k,line=balance(g)
    unif[u]+=1;sizes.append(n);supports.append(k);records.append(line)
print("full rational balance certificates",len(records),"support range",(min(supports),max(supports)),
      "number of maximum sets range",(min(sizes),max(sizes)),"uniform-all-maxima feasibility",dict(unif),
      "rational manifest sha256",sha256("\n".join(sorted(records)).encode()).hexdigest(),flush=True)
```
