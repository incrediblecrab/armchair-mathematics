```python
from itertools import combinations as cb, permutations
from collections import Counter
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from threading import Timer
import gzip, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-reciprocal-links-",dir="."))
print("certificates",dest,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def f(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def mask(g):
    return sum(1<<k for k,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

@lru_cache(None)
def compositions(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in compositions(t-i,n-1))

# After turns 9 and 11, EVERY degree-18 pivot of a 210-edge model
# has one of the following twenty links. Its link is the red graph
# on its six blue neighbours, marked by their GLOBAL deficits 18-d.
links=[]
for G in nx.graph_atlas_g():
    if len(G)!=6: continue
    G=nx.convert_node_labels_to_integers(G)
    H=tuple(sum(1<<j for j in G[i]) for i in range(6))
    h=G.number_of_edges()
    if h>10: continue
    sub=[]
    for t in range(1,64):
        U=tuple(bits(t)); k=len(U)
        he=sum((H[i]&t).bit_count() for i in U)//2
        if he<f(k+1) or (k>=5 and 2*he==k*(k-1)): break
        sub.append((U,k,he,sum((r&t)==t for r in H)))
    else:
        autos=[tuple(p[i] for i in range(6)) for p in
               nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        for z in compositions(10-h,6):
            w=tuple(d+r.bit_count() for d,r in zip(z,H))
            if any(w[i]+w[j]<=6 for i,j in G.edges()): continue
            if any(tuple(w[j] for j in p)<w for p in autos): continue
            for U,k,he,c in sub:
                s=sum(w[i] for i in U)
                if 2*he==k*(k-1) and s<18+c-(0,18,12,5,0)[k]: break
                if 94+18*k+he-s<max(f(18+k),f(19+k)-18): break
            else:
                links.append((H,z,w))
links.sort(key=lambda t:(mask(t[0]),t[2]))
assert len(links)==20
print("link ids (H, deficits, cross-blue weights)",[(mask(h),z,w) for h,z,w in links],flush=True)

# For a regular blue neighbour i of p identify the vertex p (label 6)
# and every common blue neighbour in their two links. Keep only the
# distinct labelled partial identifications modulo target automorphisms.
@lru_cache(None)
def ports(s,i,t):
    H,z,w=links[s]; K,y,v=links[t]
    common=[j for j in range(6) if j!=i and not H[i]>>j&1]
    result=set()
    for u in range(6):
        if y[u] or K[u].bit_count()!=w[i]: continue
        shared=[v for v in range(6) if v!=u and not K[u]>>v&1]
        free=tuple(bits(K[u]))
        for pi in permutations(shared):
            if any(z[j]!=y[l] for j,l in zip(common,pi)): continue
            mp=dict(zip(common,pi)); mp[6]=u
            if any((H[j]>>k^K[mp[j]]>>mp[k])&1 for j,k in cb(common,2)): continue
            # Canonicalize the unnamed slots by their deficit, connections
            # to known common vertices, and their internal red edges.
            def decoration(order):
                return (tuple(y[j] for j in order),
                        tuple(sum(((K[j]>>mp[k])&1)<<k for k in common) for j in order),
                        tuple((K[j]>>l)&1 for j,l in cb(order,2)))
            d=min(decoration(order) for order in permutations(free))
            result.add(d)
    return tuple(sorted(result))

def viable(allowed):
    allowed=set(allowed)
    while True:
        bad={s for s in allowed if any(not any(ports(s,i,t) for t in allowed)
                                      for i,d in enumerate(links[s][1]) if d==0)}
        if not bad: return sorted(allowed)
        allowed-=bad

alllive=viable(range(20))
print("greatest reciprocal fixed point",alllive,flush=True)
cases=[]
for s in alllive:
    live=viable(t for t in alllive if t>=s)
    if s not in live: continue
    H,z,w=links[s]
    opts={i:sorted(set(d for t in live for d in ports(s,i,t)))
          for i in range(6) if not z[i]}
    cases.append((s,opts))
    print("minimum link",s,"admissible types",live,
          "distinct second-star choices",{i:len(v) for i,v in opts.items()},flush=True)

class Form:
    def __init__(self):
        self.p=IDPool(); self.one=self.p.id(); self.C=[[self.one]]
    def add(self,*ls):
        u=set(ls)
        if self.one in u or any(-i in u for i in u): return
        u.discard(-self.one)
        self.C.append(sorted(u,key=lambda v:(abs(v),v)))
    def bound(self,ls,k,ge=False,cond=None):
        ls=list(ls)
        if ge: return self.bound([-x for x in ls],len(ls)-k,False,cond)
        k-=ls.count(self.one); ls=[x for x in ls if abs(x)!=self.one]
        pre=[] if cond is None else [-cond]
        if k<0: self.add(*pre); return
        if k>=len(ls): return
        if k==0:
            for x in ls: self.add(*pre,-x)
            return
        if k==len(ls)-1:
            self.add(*pre,*[-x for x in ls]); return
        cc=CardEnc.atmost(lits=ls,bound=k,vpool=self.p,encoding=EncType.seqcounter).clauses
        self.C.extend([pre+c for c in cc] if pre else cc)
    def exact(self,ls,k,cond=None):
        self.bound(ls,k,cond=cond); self.bound(ls,k,True,cond)
    def copy(self,con,a,b):
        self.add(-con,-a,b); self.add(-con,a,-b)

def instance(s,opts):
    H,z,w=links[s]; I=Form(); one=I.one; V=range(25)
    # Vertices 0..5 are the outer link, 6 is the pivot, 7..24 its side.
    B=[[-one]*25 for _ in V]
    for i,j in cb(V,2):
        if j==6: v=one
        elif i==6: v=-one
        elif j<6: v=-one if H[i]>>j&1 else one
        else: v=I.p.id()
        B[i][j]=B[j][i]=v
    side=range(7,25)
    for i in range(6): I.exact([B[i][v] for v in side],w[i])
    I.exact([B[i][j] for i,j in cb(side,2)],153-94)
    # Every side row has blue degree >=6; if a second star specifies
    # its global deficit, impose its exact blue degree instead.
    caps={}
    for v in side:
        I.bound([B[v][i] for i in V if i!=v],6,True)
        I.bound([B[v][i] for i in side if i!=v],5,True)
    def degree(v,d):
        if (v,d) not in caps:
            c=caps[v,d]=I.p.id()
            I.exact([B[v][i] for i in V if i!=v],6+d,c)
        return caps[v,d]

    # Assign unnamed slots of each second star injectively to the
    # 18-side. Its FIRST regular star may use the first w[i] side
    # labels in slot order: none of the side labels were prescribed.
    first=min(opts,key=lambda i:(len(opts[i]),-w[i],i)) if opts else None
    for i,ds in opts.items():
        d=w[i]
        common=[j for j in range(6) if j!=i and not H[i]>>j&1]
        pick=[I.p.id() for _ in ds]; I.add(*pick)
        slots={}
        for k in range(d):
            ls=[]
            for v in side:
                x=(one if v==7+k else -one) if i==first else I.p.id()
                slots[k,v]=x; ls.append(x); I.add(-x,B[i][v])
            I.add(*ls)
        for v in side:
            li=[slots[k,v] for k in range(d)]
            I.bound(li,1)
            I.add(-B[i][v],*li)
        # A feature variable lets all link options share the same
        # conditional incidence and pair-of-slots clauses.
        def feature(values):
            if len(set(values))==1: return one if values[0] else -one
            u=I.p.id()
            for sel,val in zip(pick,values): I.add(-sel,u if val else -u)
            return u
        for k in range(d):
            for dv in set(t[0][k] for t in ds):
                has=feature([t[0][k]==dv for t in ds])
                for v in side: I.add(-slots[k,v],-has,degree(v,dv))
            for j in common:
                blue=feature([not (t[1][k]>>j&1) for t in ds])
                for v in side: I.copy(slots[k,v],B[v][j],blue)
        for h,(k,l) in enumerate(cb(range(d),2)):
            blue=feature([not t[2][h] for t in ds])
            for v in side:
                for u in side:
                    if v==u: continue
                    a,b=slots[k,v],slots[l,u]
                    I.add(-a,-b,-blue,B[u][v]); I.add(-a,-b,blue,-B[u][v])

    # In a red outer pair, the entire graph has at most twelve
    # common red neighbours. For a pair of regular vertices its blue
    # neighbourhoods therefore intersect in at most one vertex.
    for i,j in cb(range(6),2):
        if not H[i]>>j&1: continue
        shared=sum(B[i][u]==B[j][u]==one for u in range(7))
        allowance=1+z[i]+z[j]-shared
        cs=[]
        for v in side:
            c=I.p.id(); I.add(-B[i][v],-B[j][v],c); cs.append(c)
        I.bound(cs,allowance)
    for u in cb(V,5): I.add(*[B[i][j] for i,j in cb(u,2)])
    return I,B

def ordering(I,B):
    V=range(25); one=I.one
    lt=[[0]*25 for _ in V]
    for i,j in cb(V,2):
        lt[i][j]=I.p.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        I.add(-lt[i][j],-lt[j][k],lt[i][k])
        I.add(lt[i][j],lt[j][k],-lt[i][k])
    N=[tuple(j for j in V if i!=j and B[i][j]!=-one) for i in V]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=I.p.id(); S[i,j]=I.p.id()
            for a in N[i]:
                if a==j: continue
                I.add(-B[i][a],-lt[a][j],L[i,j])
                I.add(-B[i][a],-lt[i][a],-lt[a][j],S[i,j])
    for i in V:
        for j in N[i]:
            F=I.p.id()
            for k in N[i]:
                if k!=j: I.add(-B[i][k],-lt[j][k],-L[k,i],F)
            for k in N[j]:
                if k!=i: I.add(-B[i][j],-lt[i][j],-F,-B[j][k],-lt[i][k],-S[k,j])
    return lt

def run(tag,I,B,lt,seconds):
    with Solver(name="g4",bootstrap_with=I.C,with_proof=True) as sol:
        timer=Timer(seconds,sol.interrupt); timer.start()
        try: ans=sol.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        if ans is None: return "UNKNOWN",sol.accum_stats()["conflicts"]
        if ans is True:
            if lt is None: return "SAT relaxation",sol.accum_stats()["conflicts"]
            m=set(sol.get_model())
            o=sorted(range(25),key=lambda i:sum(lt[j][i] in m for j in range(25) if i!=j))
            red={p for p in cb(range(25),2) if B[o[p[0]]][o[p[1]]] not in m}
            k=sum(all(p in red for p in cb(t,2)) for t in cb(range(25),5))
            ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in cb(range(25),6))
            assert (len(red),max(sum(i in p for p in red) for i in range(25)),k,ap)==(210,18,0,0)
            return "MODEL",(hex(sum(1<<k for k,p in enumerate(cb(range(25),2)) if p in red)),
                            "0/53130 K5, 0/177100 AP6")
        proof=list(sol.get_proof() or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    adds=0
    with Solver(name="g3",bootstrap_with=I.C) as v:
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c]); assert not ok,(tag,adds)
            v.add_clause(c); adds+=1
    text=("\n".join(proof)+"\n").encode()
    dim=("p cnf %d %d\n"%(I.p.top,len(I.C))+"".join(" ".join(map(str,c))+" 0\n" for c in I.C)).encode()
    for ext,raw in (("cnf",dim),("drup",text)):
        (dest/(tag+"."+ext+".gz")).write_bytes(gzip.compress(raw,compresslevel=1,mtime=0))
    return "UNSAT",(adds,sha256(text).hexdigest()[:20])

pending=[]; status=Counter()
for ix,(s,opts) in enumerate(cases):
    if time.monotonic()-start>250:
        pending.extend(i for i,_ in cases[ix:]); break
    I,B=instance(s,opts)
    u,detail=run("link%d_u"%s,I,B,None,1.8)
    if u=="UNSAT":
        print("minimum",s,"unordered",u,detail,flush=True); status["unordered UNSAT"]+=1
        continue
    lt=ordering(I,B)
    o,out=run("link%d_o"%s,I,B,lt,min(18,130/max(1,len(cases))))
    print("minimum",s,"unordered",u,detail,"ordered",o,out,flush=True)
    status[o]+=1
    if o=="UNKNOWN": pending.append(s)
    if o=="MODEL": break
print("reciprocal minimum-link outcomes",dict(status),"unresolved",pending,
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
