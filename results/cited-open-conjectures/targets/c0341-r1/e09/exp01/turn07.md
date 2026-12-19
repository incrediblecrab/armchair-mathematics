```python
from itertools import product
from functools import lru_cache
from fractions import Fraction
from math import lcm
from collections import Counter
from random import Random
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
rng=Random(734071)
def ids(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
def mask(it): return sum(1<<j for j in it)
def ed(u,v): return (u,v) if u<v else (v,u)
def X(i): return (9+i%9,i%9,18+i%9)
H=nx.Graph()
H.add_nodes_from(range(38))
for i in range(9):
    t,a,d=X(i); T,A,D=X(i+1); r=27+i
    H.add_edges_from([(36,t),(37,d),(a,t),(a,d),(t,T),(d,D)])
    H.add_edges_from((r,x) for x in (t,a,d,T,A,D))
edges=sorted(ed(u,v) for u,v in H.edges())
ix={e:i for i,e in enumerate(edges)}
def E(u,v): return ix[ed(u,v)]
U=(1<<108)-1
P=(1<<36)-1
V=(1<<38)-1
internal=mask(j for j,(u,v) in enumerate(edges) if v<36)
cy={3:[],5:[],7:[]}
def walk(v,u,seen,n,first,m):
    if n in cy and first<u and H.has_edge(u,v):
        cy[n].append(m|1<<E(u,v))
    if n<7:
        for w in H[u]:
            if w>v and not seen>>w&1:
                walk(v,w,seen|1<<w,n+1,w if n==1 else first,m|1<<E(u,w))
for v in H: walk(v,v,1<<v,1,-1,0)
assert [len(x) for x in cy.values()]==[72,252,2088]
anchors=[int(x,16) for x in [
    "629fd5c39735c32e72cf63d2cad","1f8330bbe1fdc3e3727c3cfe9c9",
    "b43a9672ba32730b07b9f85d536","b90e497cba95c72b2bb7ecbd8d3",
    "6d277dd968f7c723a7d3acb953a"]]
reps=[(36,9),(0,9),(0,27),(9,10),(9,27)]
def repair(m,j):
    F=nx.Graph(); F.add_nodes_from(H)
    F.add_edges_from(edges[k] for k in ids(m))
    u,v=edges[j]; G=F.copy(); G.remove_edge(u,v)
    G.add_edges_from([(u,38),(38,39),(39,v)])
    assert nx.check_planarity(G)[0] and all(c&m!=c for c in cy[3]+cy[5])
    assert all(c&m!=c or c>>j&1 for c in cy[7])
    return F,G

# Determine what the five existing repaired witnesses actually certify,
# rather than interpreting their unit-weight lower bounds as chi_f.
for i,(m,e) in enumerate(zip(anchors,reps)):
    F,G=repair(m,E(*e))
    sets=list(nx.find_cliques(nx.complement(G)))
    cols=[v for S in sets for v in S]
    ip=np.cumsum([0]+[len(S) for S in sets])
    A=csr_matrix((np.ones(len(cols)),cols,ip),shape=(len(sets),40))
    r=linprog(-np.ones(40),A_ub=A,b_ub=np.ones(len(sets)),method="highs-ds")
    assert r.success
    W=[Fraction(float(x)).limit_denominator(10**6) for x in r.x]
    scale=lcm(*(x.denominator for x in W))
    w=[int(x*scale) for x in W]
    aw=max(sum(w[v] for v in S) for S in sets)
    lb=Fraction(sum(w),aw)
    L=[(S,Fraction(float(-x)).limit_denominator(10**6))
       for S,x in zip(sets,r.ineqlin.marginals) if x < -1e-9]
    b=lcm(*(x.denominator for _,x in L))
    cover=[0]*40; a=0
    for S,x in L:
        n=int(b*x); a+=n
        for v in S: cover[v]+=n
    assert min(w)>=0 and min(cover)>=b and Fraction(a,b)==lb
    print("anchor",i,"alpha",max(map(len,sets)),"maximal sets",len(sets),
          "exact chi_f",str(lb),"coloring (a,b)",(a,b),"dual total/max",sum(w),aw,flush=True)
    if 3*sum(w)>7*aw:
        print("COUNTEREXAMPLE",hex(m),e,"w",w,flush=True)
        raise SystemExit

group=[]
for a,d,sw in product(range(9),(-1,1),range(2)):
    def perm(v):
        if v>=36: return v^sw
        k,i=divmod(v,9)
        if sw and k in (1,2): k=3-k
        return 9*k+(a+d*i-(k==3 and d<0))%9
    group.append([E(perm(u),perm(v)) for u,v in edges])
def imgs(c):
    js=list(ids(c))
    return {mask(p[j] for j in js) for p in group}
@lru_cache(maxsize=140000)
def induced(S):
    return mask(j for j,(u,v) in enumerate(edges) if S>>u&1 and S>>v&1)
def independent(m,D,cap):
    adj=[D&~(1<<i) for i in range(38)]
    for j in ids(m):
        u,v=edges[j]; adj[u]&=~(1<<v); adj[v]&=~(1<<u)
    out=[]
    def visit(Q,h,S):
        if Q.bit_count()<h: return
        if h==1:
            for v in ids(Q):
                out.append(S|1<<v)
                if len(out)==cap: break
            return
        order=[]; bound=[]; r=Q; n=0
        while r:
            n+=1; q=r
            while q:
                b=q&-q; v=b.bit_length()-1
                r^=b; q=(q^b)&~adj[v]
                order.append(v); bound.append(n)
        for i in range(len(order)-1,-1,-1):
            if bound[i]<h: break
            v=order[i]; b=1<<v
            visit(Q&adj[v],h-1,S|b)
            if len(out)==cap: return
            Q^=b
    visit(D,17,0)
    return out

# Canonicalize the two nine-bit rim masks of an edge-minimal core.
# This is only a choice of coordinates, NOT an invariance assumption.
rim=[[E(k+i,k+(i+1)%9) for i in range(9)] for k in (9,18)]
ri=[[mask((a+d*i-int(d<0))%9 for i in ids(t))
     for a,d in product(range(9),(-1,1))] for t in range(512)]
tops=sorted({max(xs) for xs in ri},key=lambda t:(t.bit_count(),t))
lower={}
for t in tops:
    lower[t]=[u for u in range(512) if
              all((t,u)>=(x,y) and (t,u)>=(y,x) for x,y in zip(ri[t],ri[u]))]

class Cuts:
    def __init__(self,s,top,D):
        self.s=s; self.top=top; self.D=D; self.vars={}; self.seen=set()
        self.sep=mask((*X(0),*X(4)))|(D&~P)
        self.L=mask([z for i in (1,2,3) for z in X(i)]+list(range(27,31)))
        self.R=D&~(self.sep|self.L)
        assert not any(((1<<u)&self.L and (1<<v)&self.R) or
                       ((1<<u)&self.R and (1<<v)&self.L) for u,v in edges)
    def clause(self,v,z):
        if (v,z) not in self.seen:
            self.seen.add((v,z)); self.s.add_clause(([v] if v else [])+[j+1 for j in ids(z)])
    def sepadd(self,S):
        B=S&self.sep
        if B not in self.vars:
            h=self.top+1; self.top+=14; self.vars[B]=h
            for i in range(13): self.s.add_clause([-(h+i+1),h+i])
        lit=self.vars[B]+(S&self.L).bit_count()
        self.clause(lit,induced(B|(S&self.L)))
        self.clause(-lit,induced(B|(S&self.R)))
    def add(self,ss,seed=False):
        for S in ss: self.sepadd(S)
        cs=sorted({induced(S) for S in ss},key=int.bit_count)
        for i,c in enumerate(cs[:32 if seed else 12]):
            if seed or (i<2 and len(self.seen)<90000):
                for x in imgs(c): self.clause(0,x)
            else: self.clause(0,c)

def build(iscore,polehit):
    D=internal if iscore else U
    s=Solver(name="cadical195")
    marks=[] if iscore and polehit else [109+j for j in ids(D)]
    top=216
    if marks:
        enc=CardEnc.atmost(marks,1,top_id=top,encoding=EncType.seqcounter)
        s.append_formula(enc.clauses); top=enc.nv
        for q in marks: s.add_clause([-q,q-108])
    for n,C in cy.items():
        for c in C:
            if c&~D: continue
            J=list(ids(c))
            conditional=n==7 and not (polehit and not c&~internal)
            s.add_clause([-j-1 for j in J]+([109+j for j in J] if conditional else []))
    guards={}
    if iscore:
        cache={}
        for z in range(36):
            for u,w in product([v for v in H[z] if v<36],repeat=2):
                if u==w: continue
                out=[-E(u,z)-1,-E(w,z)-1]
                for v in H[u]:
                    if v>=36 or v in (w,z): continue
                    a=E(u,v)+1
                    if H.has_edge(w,v):
                        key=(a,-E(w,v)-1)
                        if key not in cache:
                            top+=1; cache[key]=top
                            for b in key: s.add_clause([-top,b])
                        a=cache[key]
                    out.append(a)
                s.add_clause(out)
        for t in tops:
            top+=1; g=guards[t]=top
            for i,j in enumerate(rim[0]): s.add_clause([-g,(j+1)*(1 if t>>i&1 else -1)])
            for u in set(range(512))-set(lower[t]):
                s.add_clause([-g]+[(j+1)*(-1 if u>>i&1 else 1) for i,j in enumerate(rim[1])])
    C=Cuts(s,top,P if iscore else V)
    for m in anchors: C.add(independent(m,C.D,160),True)
    return s,C,guards

def search(polehit,stop):
    outer,A,guard=build(True,polehit)
    full,B,_=build(False,polehit)
    unresolved=set(tops); pending={}; stats=Counter(); block=set()
    def solve(s,ass,budget):
        s.conf_budget(budget)
        return s.solve_limited(assumptions=ass)
    def extract(s,D):
        M=set(s.get_model())
        return mask(j for j in ids(D) if j+1 in M),M
    def generalize(K):
        # All full-solver clauses are valid without the planting assumptions.
        # Shrink an UNSAT assumption core only on an explicit UNSAT answer.
        end=min(stop,monotonic()+.055)
        for size in (5,2,1):
            order=list(K); rng.shuffle(order)
            for i in range(0,len(order),size):
                if monotonic()>=end: return K
                W=K.difference(order[i:i+size])
                if W!=K and solve(full,list(W),80) is False:
                    K=set(full.get_core() or [])
        return K
    print("search polehit",polehit,"rim cases",len(tops),"rim pair orbits",
          sum(map(len,lower.values())),flush=True)
    while unresolved and monotonic()<stop:
        for t in sorted(unresolved,key=lambda t:(t.bit_count(),t)):
            if monotonic()>=stop: break
            until=min(stop,monotonic()+1.35)
            while monotonic()<until:
                if t not in pending:
                    ok=solve(outer,[guard[t]],1900)
                    if ok is None: continue
                    if not ok:
                        unresolved.remove(t); break
                    m,_=extract(outer,internal)
                    ss=independent(m,P,64); stats["core models"]+=1
                    if ss:
                        A.add(ss); continue
                    J=m; order=list(ids(m)); rng.shuffle(order)
                    for j in order:
                        if not independent(J^(1<<j),P,1): J^=1<<j
                    pending[t]=[j+1 for j in ids(J)]
                    stats["plantings"]+=1
                fixed=pending[t]
                ok=solve(full,fixed,1700)
                if ok is None: continue
                if ok is False:
                    K=generalize(set(full.get_core() or []))
                    assert K<=set(fixed)
                    stats["sum planted edges"]+=len(fixed)
                    stats["sum blocking edges"]+=len(K)
                    for c in imgs(mask(q-1 for q in K)):
                        if c not in block:
                            block.add(c)
                            clause=[-j-1 for j in ids(c)]
                            outer.add_clause(clause); full.add_clause(clause)
                    del pending[t]; stats["refutations"]+=1
                    continue
                m,M=extract(full,U)
                ss=independent(m,V,64); stats["full models"]+=1
                if ss:
                    B.add(ss); continue
                js=[j for j in ids(m) if 109+j in M]
                j=js[0] if js else next(ids(m))
                F,G=repair(m,j)
                a=max(map(len,nx.find_cliques(nx.complement(F))))
                b=max(map(len,nx.find_cliques(nx.complement(G))))
                assert a<=16 and b==a+1 and 120>7*b
                print("COUNTEREXAMPLE",hex(m),edges[j],a,b,flush=True)
                return True
        print("polehit",polehit,"excluded",len(tops)-len(unresolved),"of",len(tops),
              "pending",len(pending),"cores refuted",stats["refutations"],
              "t",round(monotonic()-start,1),flush=True)
    print("FINAL polehit",polehit,"unresolved canonical upper rims",
          [hex(t) for t in sorted(unresolved)],"counts",dict(stats),
          "blocking clauses",len(block),flush=True)
    outer.delete(); full.delete()
    return not unresolved

# If every seven uses a pole, the pole-deleted graph has odd girth at
# least nine. This includes every possible pole-edge repair and the
# no-seven case. If exhausted, remove this restriction entirely.
if search(True,start+274) and monotonic()<start+268:
    search(False,start+274)
```
