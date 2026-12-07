```python
from itertools import combinations as cb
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
cert=Path(mkdtemp(prefix="ap6-210-a95-",dir="."))
print("certificates",cert,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1:
            g[i]|=1<<j
            g[j]|=1<<i
    return tuple(g)

def mask(g):
    return sum(1<<k for k,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

def floor_red(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def cliques(g,bound):
    def go(t,u):
        while t:
            b=t&-t; t^=b; i=b.bit_length()-1
            v=u+(i,)
            yield v
            if len(v)<bound: yield from go(t&g[i],v)
    yield from go((1<<len(g))-1,())

def complement(g):
    return tuple(((1<<len(g))-1)^r^(1<<i) for i,r in enumerate(g))

# Retain the actual near-extremal ordered core's unordered labels:
# 0..11 are its triangle-free side, 12..17 its complement.
A=adj(18,0x7ef5f1eaf87fb7a9fa9bfb3ffa1fd99ff40)
TA=(1<<12)-1
assert sum((A[i]&TA).bit_count() for i in range(12))==58
assert mask(A).bit_count()==95
AC=list(cliques(A,4))
assert max(map(len,AC))==3

# Enumerate all (not just isolate-compatible) outward weight profiles.
# Keep the atlas labels; different profiles for one H share one SAT search.
@lru_cache(None)
def comps(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comps(t-i,n-1))

groups=[]
for G in nx.graph_atlas_g():
    if len(G)!=6: continue
    G=nx.convert_node_labels_to_integers(G)
    H=tuple(sum(1<<j for j in G[i]) for i in range(6))
    h=G.number_of_edges(); deg=tuple(map(int.bit_count,H))
    if h>11: continue
    sub=[]; req=[]
    for t in range(1,64):
        U=tuple(bits(t)); k=len(U)
        he=sum((H[i]&t).bit_count() for i in U)//2
        if he<floor_red(k+1): break
        sub.append((U,95+18*k+he-max(floor_red(18+k),floor_red(19+k)-18)))
        if he==k*(k-1)//2:
            if k>=5: break
            c=sum((r&t)==t for r in H)
            req.append((U,18+c-(0,18,12,5,0)[k]))
    else:
        autos=[tuple(p[i] for i in range(6)) for p in
               nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        ps=[]
        for z in comps(11-h,6):
            w=tuple(x+y for x,y in zip(deg,z))
            if any(sum(w[i] for i in u)<b for u,b in req): continue
            if any(sum(w[i] for i in u)>b for u,b in sub): continue
            if any(tuple(w[j] for j in p)<w for p in autos): continue
            ps.append(w)
        if ps: groups.append((H,ps))
assert sum(len(ps) for H,ps in groups)==536
print("210 a=95",len(groups),"unordered H shapes, 536 labelled-weight orbits",flush=True)

class CNF:
    def __init__(self):
        self.p=IDPool(); self.one=self.p.id(); self.c=[[self.one]]
    def add(self,*lits):
        z=set(lits)
        if self.one in z or any(-i in z for i in z): return
        z.discard(-self.one)
        self.c.append(sorted(z,key=lambda x:(abs(x),x)))
    def andvar(self,ls):
        ls=tuple(dict.fromkeys(x for x in ls if x!=self.one))
        if -self.one in ls: return -self.one
        if not ls: return self.one
        if len(ls)==1: return ls[0]
        u=self.p.id()
        for x in ls: self.add(-u,x)
        self.add(u,*[-x for x in ls])
        return u
    def bound(self,ls,k,atleast=False,guard=None):
        ls=list(ls)
        if atleast: return self.bound([-x for x in ls],len(ls)-k,False,guard)
        k-=ls.count(self.one)
        ls=[x for x in ls if abs(x)!=self.one]
        if k>=len(ls): return
        pre=[] if guard is None else [-guard]
        if k<0: self.add(*pre); return
        if k==0:
            for x in ls: self.add(*pre,-x)
            return
        if len(ls)<=9 and (k==1 or k>=len(ls)-2):
            for U in cb(ls,k+1): self.add(*pre,*[-x for x in U])
            return
        clauses=CardEnc.atmost(lits=ls,bound=k,vpool=self.p,encoding=EncType.seqcounter).clauses
        self.c.extend([pre+c for c in clauses] if pre else clauses)

def make(H,ps,ordered):
    I=CNF(); one=I.one; V=range(25)
    R=[[-one]*25 for _ in V]
    for off,g in ((0,A),(18,H)):
        for i,j in cb(range(len(g)),2):
            R[off+i][off+j]=R[off+j][off+i]=one if g[i]>>j&1 else -one
    for i in range(18):
        R[i][24]=R[24][i]=one
        for j in range(18,24): R[i][j]=R[j][i]=I.p.id()
    # Restrict to one canonical vector per H-automorphism orbit, without
    # sorting any outsider labels by their positions in the unknown order.
    pick=[I.p.id() for w in ps]
    I.add(*pick)
    for j in range(6):
        ls=[-R[i][18+j] for i in range(18)]
        for t in sorted(set(w[j] for w in ps)):
            u=I.p.id()
            for v,w in zip(pick,ps):
                if w[j]==t: I.add(-v,u)
            I.bound(ls,t,guard=u); I.bound(ls,t,atleast=True,guard=u)
    for i in V: I.bound((R[i][j] for j in V if i!=j),18)
    # Any red clique has at most 18,12,5,0 common red neighbours
    # according as its size is 1,2,3,4. For fixed cliques wholly on
    # either side the intersection consists of constants and small ANDs.
    HC=list(cliques(H,5))
    for clique_list,off,g,other in [(AC,0,A,range(18,24)),(HC,18,H,range(18))]:
        for u in clique_list:
            r=len(u)
            if r==1: continue
            block=sum(1<<i for i in u)
            fixed=sum((row&block)==block for row in g)+(off==0)
            ls=[I.andvar(R[off+i][v] for i in u) for v in other]
            I.bound(ls,(0,18,12,5,0)[r]-fixed)
    for u in AC:
        for v in HC:
            if len(u)+len(v)==5: I.add(*[-R[i][18+j] for i in u for j in v])
    # Blue clique bound on mixed sets; the outer pivot is red-complete
    # to A, so it cannot occur in a mixed blue clique.
    AB=list(cliques(complement(A),5)); HB=list(cliques(complement(H),5))
    for u in AB:
        for v in HB:
            if len(u)+len(v)==6: I.add(*[R[i][18+j] for i in u for j in v])
    # The complement of T has 13 vertices. For any T' subset of T,
    # its complement still obeys the density bound. In particular,
    # T itself requires at least 11 blue cut edges, seven already
    # supplied by A\T. Apply the same cut to T minus one or two vertices.
    for k in (10,11,12):
        for u in cb(range(12),k):
            t=sum(1<<i for i in u)
            a=sum((A[i]&t).bit_count() for i in u)//2
            fixed_blue=sum((complement(A)[i]&~t).bit_count() for i in u)
            need=a+k*(25-k)+floor_red(25-k)-210-fixed_blue
            if need>0: I.bound([-R[i][j] for i in u for j in range(18,24)],need,True)
    # A tight outsider red pair must miss exactly the unique 12-side
    # T in its common red-to-A complement.
    for v,w in zip(pick,ps):
        for i,j in cb(range(6),2):
            if H[i]>>j&1 and w[i]+w[j]==6:
                for t in range(12):
                    I.add(-v,R[t][18+i]); I.add(-v,R[t][18+j])
                for t in range(12,18):
                    I.add(-v,-R[t][18+i],-R[t][18+j])
                    I.add(-v,R[t][18+i],R[t][18+j])
    if not ordered: return I,R,None
    lt=[[0]*25 for _ in V]
    for i,j in cb(V,2):
        lt[i][j]=I.p.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        I.add(-lt[i][j],-lt[j][k],lt[i][k])
        I.add(lt[i][j],lt[j][k],-lt[i][k])
    for i,j in cb(range(18),2):
        if not (A[i]^A[j])&~((1<<i)|(1<<j)): I.add(lt[i][j])
    N=[tuple(j for j in V if j!=i and R[i][j]!=one) for i in V]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=I.p.id(); S[i,j]=I.p.id()
            for z in N[i]:
                if z!=j:
                    I.add(R[i][z],-lt[z][j],L[i,j])
                    I.add(R[i][z],-lt[i][z],-lt[z][j],S[i,j])
    for b in V:
        for e in N[b]:
            F=I.p.id()
            for f in N[b]:
                if f!=e: I.add(R[b][f],-lt[e][f],-L[f,b],F)
            for c in N[e]:
                if c!=b: I.add(R[b][e],-lt[b][e],-F,R[e][c],-lt[b][c],-S[c,e])
    return I,R,lt

def check_model(m,R,lt):
    V=range(25)
    o=sorted(V,key=lambda i:sum(lt[j][i] in m for j in V if i!=j))
    red={p for p in cb(V,2) if R[o[p[0]]][o[p[1]]] in m}
    k5=sum(all(p in red for p in cb(u,2)) for u in cb(V,5))
    ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
           for a,b,c,d,e,f in cb(V,6))
    deg=max(sum(i in p for p in red) for i in V)
    assert (len(red),deg,k5,ap)==(210,18,0,0)
    print("ORDERED MODEL",hex(sum(1<<k for k,p in enumerate(cb(V,2)) if p in red)),
          "counts (210,18,0/53130,0/177100)",flush=True)

def run(label,I,R,lt,seconds):
    with Solver(name="g4",bootstrap_with=I.c,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt); timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        if ans is True:
            if lt is not None: check_model(set(s.get_model()),R,lt)
            return "SAT",s.accum_stats()["conflicts"]
        if ans is None: return "UNKNOWN",s.accum_stats()["conflicts"]
        proof=s.get_proof() or []
    if not proof or proof[-1].strip()!="0": proof=list(proof)+["0"]
    with Solver(name="g3",bootstrap_with=I.c) as v:
        adds=0
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-l for l in c])
            assert not ok,(label,adds,line)
            v.add_clause(c); adds+=1
    text="\n".join(proof)+"\n"
    cnf="p cnf %d %d\n"%(I.p.top,len(I.c))+"".join(" ".join(map(str,c))+" 0\n" for c in I.c)
    for ext,raw in [("cnf",cnf),("drup",text)]:
        (cert/(label+"."+ext+".gz")).write_bytes(gzip.compress(raw.encode(),compresslevel=2,mtime=0))
    return "UNSAT",(adds,sha256(text.encode()).hexdigest()[:16])

# Small and tight groups first, so that a time limit cannot masquerade
# as a complete profile exclusion. Rebuilt CNFs deterministically allow
# the search to resume by H mask.
groups.sort(key=lambda t:(len(t[1]),mask(t[0])))
done=Counter(); unresolved=[]; witness=False
for idx,(H,ps) in enumerate(groups):
    if time.monotonic()-start>257:
        unresolved.extend((mask(h),len(p),"not started") for h,p in groups[idx:]); break
    hm=mask(H)
    I,R,_=make(H,ps,False)
    u,uc=run("H%d_unordered"%hm,I,R,None,0.9)
    if u=="UNSAT":
        done["unordered UNSAT"]+=len(ps)
        print(hm,len(ps),u,uc,flush=True); continue
    I,R,lt=make(H,ps,True)
    o,oc=run("H%d_ordered"%hm,I,R,lt,2.4)
    print(hm,len(ps),"unordered",u,"ordered",o,oc,flush=True)
    if o=="UNSAT": done["ordered UNSAT"]+=len(ps)
    elif o=="SAT": witness=True; break
    else: unresolved.append((hm,len(ps),"unknown"))
print("210 a=95 orbit coverage",dict(done),"unresolved",unresolved,
      "ordered model",witness,"elapsed",round(time.monotonic()-start,1),flush=True)
```
