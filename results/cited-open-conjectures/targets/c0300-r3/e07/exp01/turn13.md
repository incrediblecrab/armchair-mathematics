```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from hashlib import sha256
import base64, zlib, warnings
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import linprog
from fractions import Fraction

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")

def unpack(s):
    return [nx.from_graph6_bytes(t) for t in zlib.decompress(base64.b85decode(s)).splitlines()]

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

additive = unpack("c-pO%OKyWO5Qg`?)NhAGLxm!TW<htepi+DP6LcPihEN9w#Y&Ke8GoLa4gZYPjQ|Bi96<7yUjXn9Bzdo*&06?W218b;$_z~~$sW!4#w%#dP(o9Jrb?)6AJl{eA5@tTlu3wD1d%Q>iw=!qb_4y=N4pIT&p==0>G$){WKi5g5qspNl{sA$N}*mT+!l(TEY!NC{;Kazx6MuUS*$mq={~3YIDAIfSEy=exuq82=bSp@K<k`Vh5tXaT&M-K=&6WDob;V3uG!5ra&As<criQ*Dj<)KX@!l}X2WZtG^q3R0Gb?%ZD>0~KewROo`%^|9;%?t$h0H;wxRBXbkyr2iuJXht_|C%K|WsAo6?*y*Icg~PYtOusd%-{E<vdX#RNqGDlM?z)7{YNb7G{<&w)cFzxilnjqj0E-_6i4LsRVeMV>C8<(xA1Lzm$@sgn(A!|%@roaOqsz;EZ6rfXw{h76@j=r41UFUk")
cut26 = unpack("c-pO%!EVAZ42JK#)Nd0eGgZiRJ8;ZUCxNuXwD-Tvj#H{_El}1-P28mU@;kB9eD0)qhX||?kRjeA?@`zbo^3!CWWCJx9L*#|NySKBiJ2repJbJLC>e{LcfbcKFX}alwMCc?u(?nP89*0(wMyLp#Q-%~*;@`3M-<VNxqwTjjpw_dX>gyDk4yQUj4cK|o7om7<9_JGp7NhP1y#jbpm};vL&6XD9a`OYcxIv5?oUHY@jh2=TcB=x$u1Aql=`Zi)2BD_-3cscQw0QwH&*RyNa4k$N&mJj)?rzw9NeQ3rT7i?@+Rm5KGl|RDkoQo>^uvSY;%`TN*AShOsR}1)o#A~U%NFL^}}P!LaP;PKjer9KUu1=l8ea{X6YjCp`IS%6*f1Z+9yz?Dg0I_K=lQ*7uZB1z~|a{v&!2f%@cHEo6c;f@!ERc)YyJh>0BsHL-j7`f8D1GRJqLyxqmlwj{Bp~huv>2q;|H*zWgmbr1F{~6CQ_-#c6RauKpB1r*PjcXCAUk>w*Ej+^5uCKm8GC-RI?@x0HSZk4_yP")
subdivided = unpack("c-p0qu?oX53`F<-)X6BIh79i3A%n&Y9sB>#vzoLG4k4+r1(tn0-^m|3W$lpRf|M;`f<hF$fq`cvcmm6#!;K{@H?|!m6d<&55a`8EK`}$Gn^1{&I}2T$+P2eDNQ91UPJJH60jFgf%tCAMvI=xq>^Q&5RQ1(NX{ZHi6*R2s-_Sz3S5V!Z>GAl#GyTRN+v2aFpZL!<XnuDq=nKJ6<MR")
cubic = [nx.from_graph6_bytes(b"_hCGKE?O?@_AG@C???W?G??K?GO??O?AC??C???_???_??DA??O?G?G???AOG??@?_??????GWA??A????GS")]
assert list(map(len,(additive,cut26,subdivided,cubic))) == [25,24,10,1]

class Bank:
    def __init__(self):
        self.items=[]
        self.buckets=defaultdict(list)
    def insert(self,g):
        k=nx.weisfeiler_lehman_graph_hash(g,iterations=5)
        for i in self.buckets[k]:
            if nx.is_isomorphic(self.items[i],g):
                return i,False
        i=len(self.items)
        self.buckets[k].append(i)
        self.items.append(g)
        return i,True

hosts=Bank()
sources=defaultdict(set)
for label,graphs in [("A",additive),("T",cut26),("P+",subdivided),("P0",cubic)]:
    for g in graphs:
        i,_=hosts.insert(g)
        assert label not in sources[i]
        sources[i].add(label)
print("merged edge-maximal census",len(hosts.items),
      "by provenance",dict(Counter("/".join(sorted(x)) for x in sources.values())),
      "by edges",dict(sorted(Counter(g.number_of_edges() for g in hosts.items).items())),flush=True)

def adjacency(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def oracle(A,w=None):
    if w is None:
        w=[1]*len(A)
    @cache
    def f(s):
        if not s:
            return 0
        b=s&-s;t=s^b;i=b.bit_length()-1
        return max(f(t),w[i]+f(t & ~A[i]))
    return f

def square_pairs(g):
    c=set()
    for i,j in combinations(g,2):
        for x,y in combinations(set(g[i])&set(g[j]),2):
            c.add(frozenset(tuple(sorted(e)) for e in [(i,x),(x,j),(j,y),(y,i)]))
    return any(s&t for s,t in combinations(c,2))

def verify_and_color(g):
    A=adjacency(g);V=(1<<32)-1
    assert len(g)==32 and nx.is_connected(g) and nx.check_planarity(g)[0]
    assert all(2<=s.bit_count()<=3 for s in A) and not any(nx.triangles(g).values())
    assert not square_pairs(g)
    for u,v in combinations([i for i in g if g.degree(i)==2],2):
        if not g.has_edge(u,v) and not (A[u]&A[v]):
            h=g.copy();h.add_edge(u,v)
            assert not nx.check_planarity(h)[0]
    f=oracle(A)
    assert f(V)==12
    def gen(s,m):
        if not s:
            yield m
            return
        b=s&-s;t=s^b;u=t&~A[b.bit_length()-1]
        if f(t)==f(s):
            yield from gen(t,m)
        if 1+f(u)==f(s):
            yield from gen(u,m|b)
    ms=list(gen(V,0));f.cache_clear()
    # Find witnesses directly in vertex/color variables. Independently
    # check every resulting column against the complete maximum-set list.
    cnf=[];top=256
    for i in g:
        eq=CardEnc.equals(list(range(8*i+1,8*i+9)),3,top_id=top)
        cnf.extend(eq.clauses);top=eq.nv
    for i,j in g.edges():
        cnf.extend([-(8*i+c),-(8*j+c)] for c in range(1,9))
    i,j=next(iter(g.edges()))
    cnf.extend([[8*i+c] for c in (1,2,3)]+[[8*j+c] for c in (4,5,6)])
    cert=None
    with Solver(name="g3",bootstrap_with=cnf) as sol:
        sol.conf_budget(30000)
        if sol.solve_limited() is True:
            pos=set(sol.get_model())
            cert=[(sum(1<<i for i in g if 8*i+c in pos),Fraction(1,8)) for c in range(1,9)]
    if cert is None:
        M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
        lp=linprog(np.zeros(len(ms)),A_eq=M,b_eq=[3/8]*32,method="highs-ds")
        if not lp.success:
            assert lp.status==2
            dual=linprog([0]*32+[1],A_ub=np.column_stack([M.T,-np.ones(len(ms))]),b_ub=np.zeros(len(ms)),
                         A_eq=[[1]*32+[0]],b_eq=[1],bounds=[(-1,1)]*32+[(None,None)],method="highs-ds")
            assert dual.success
            w=[round(float(t)*10**12) for t in dual.x[:32]];K=1+2*sum(map(abs,w));w=[t+K for t in w]
            aw=oracle(A,w)(V)
            assert min(w)>=0 and 8*aw<3*sum(w)
            raise SystemExit(("COUNTEREXAMPLE",g6(g),w,aw,8*aw,3*sum(w)))
        import sympy as sp
        ix=np.flatnonzero(lp.x>1e-10)
        C=sp.Matrix(M[:,ix].tolist());rhs=sp.Matrix([sp.Rational(3,8)]*32)
        x,free=C.gauss_jordan_solve(rhs)
        assert not free.rows and C*x==rhs
        cert=[(ms[j],Fraction(int(z.p),int(z.q))) for j,z in zip(ix,x)]
    assert min(p for s,p in cert)>=0 and sum(p for s,p in cert)==1
    assert {s for s,p in cert}<=set(ms) and all(sum(p for s,p in cert if s>>v&1)==Fraction(3,8) for v in g)
    # This proves the lower bound for ALL six-marks (ceil(402/8)=51).
    # Three disjoint edges give marks attaining it, checked by weighted DP.
    matching=sorted(tuple(sorted(e)) for e in nx.maximal_matching(g))[:3]
    marks=set(sum((list(e) for e in matching),[]))
    assert len(marks)==6
    w=[4+int(v in marks) for v in g]
    assert oracle(A,w)(V)==51
    return ms,cert,sorted(marks)

records=[];sizes=defaultdict(list);supports=Counter();bridge=Counter()
resids={28:Bank(),29:Bank()};splits=Counter()
for g in hosts.items:
    ms,c,marks=verify_and_color(g)
    edges=g.number_of_edges()
    sizes[edges].append(len(ms));supports[len(c)]+=1
    if next(iter(nx.bridges(g)),None) is not None:
        bridge[edges]+=1
    records.append(g6(g)+" "+",".join(f"{m:08x}:{p}" for m,p in c))
    if edges==48:
        print("cubic graph6",g6(g),"12-sets",len(ms),"certificate",records[-1].split()[1],
              "minimizing six marks",marks,flush=True)
    lo=min(dict(g.degree()).values())
    for v in g:
        if g.degree(v)!=lo:
            continue
        r=g.subgraph(set(g)-set(g[v])-{v}).copy()
        n=len(r)
        _,fresh=resids[n].insert(r)
        if fresh:
            a=nx.convert_node_labels_to_integers(r)
            assert oracle(adjacency(a))((1<<n)-1)==11
            splits[n,tuple(sorted(map(len,nx.connected_components(r))))]+=1
print("exact balance support sizes",dict(supports),"12-set count ranges",
      {e:(len(z),min(z),max(z)) for e,z in sorted(sizes.items())},
      "bridge hosts",dict(sorted(bridge.items())),flush=True)
print("minimum-degree deletion residual counts",dict(sorted(splits.items())),flush=True)
blob="\n".join(sorted(records)).encode()
print("certificate manifest sha256",sha256(blob).hexdigest(),
      "lines",len(records),"verified sharp min over six marks of alpha_(4+1_T) = 51 on every host",flush=True)

# Downward closure is a separate consistency check: every edge-maximal
# member of the resulting tight connected catalog must be an input type.
connected=Bank()
for g in hosts.items:
    assert connected.insert(g)[1]
for g in connected.items:
    for u,v in list(g.edges()):
        if min(g.degree(u),g.degree(v))<3:
            continue
        h=g.copy();h.remove_edge(u,v)
        if not nx.is_connected(h):
            continue
        A=adjacency(h)
        # Any newly available 13-set must contain both ends of this edge.
        s=((1<<32)-1)&~(A[u]|A[v]|(1<<u)|(1<<v))
        if oracle(A)(s)<=10:
            connected.insert(h)
print("tight connected downward closure",len(connected.items),
      "counts by edge count",dict(sorted(Counter(g.number_of_edges() for g in connected.items).items())),
      flush=True)
```
