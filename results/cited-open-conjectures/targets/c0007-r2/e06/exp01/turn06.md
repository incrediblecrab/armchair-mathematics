```python
from itertools import combinations as cb
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import gzip
import time
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = time.monotonic()
certdir = Path(mkdtemp(prefix="ap6-turn6-", dir="."))
print("certificate directory", certdir, flush=True)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def adj(n, m):
    g = [0]*n
    for b,(i,j) in enumerate(cb(range(n),2)):
        if m >> b & 1:
            g[i] |= 1<<j
            g[j] |= 1<<i
    return tuple(g)

def mask(g):
    return sum(1<<b for b,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

def floor_red(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def outside(J,H,W):
    g = list(J)+[x<<6 for x in H]+[63]
    for j in range(6): g[j] |= 1<<12
    for i,v in enumerate(W):
        g[6+i] |= 63^v
        for j in bits(63^v): g[j] |= 1<<(6+i)
    return tuple(g)

@lru_cache(None)
def compositions(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in compositions(t-i,n-1))

def rooted94():
    for A in nx.graph_atlas_g():
        if len(A)!=6: continue
        A = nx.convert_node_labels_to_integers(A)
        J = tuple(sum(1<<j for j in A[i]) for i in range(6))
        h = A.number_of_edges()
        # The unique T receives no blue edges from an outer endpoint
        # of a tight red pair. Hence e(T^c)=34+h, requiring h>=2.
        if h<2: continue
        autos = list(nx.algorithms.isomorphism.GraphMatcher(A,A).isomorphisms_iter())
        for base in (28,29):
            extra = base+72-h-94
            if extra<0: continue
            for z in compositions(extra,6):
                q = tuple(J[i].bit_count()+z[i] for i in range(6))
                if any(tuple(q[p[i]] for i in range(6))<q for p in autos): continue
                for t in range(1,64):
                    u = tuple(bits(t)); k = len(u)
                    e = sum((J[i]&t).bit_count() for i in u)//2
                    s = sum(q[i] for i in u)
                    if e<floor_red(k) or base+12*k+e-s<floor_red(12+k): break
                    if 2*e==k*(k-1):
                        if k>=4: break
                        c = sum(all(J[i]>>j&1 for i in u) for j in range(6))
                        if 12+c-s>(0,12,5,0)[k]: break
                else:
                    alts = []
                    for t in range(1,64):
                        u = tuple(bits(t)); k = len(u)
                        if any(12-k-q[i]+(J[i]&t).bit_count()>5 for i in u): continue
                        if any((J[i]&J[j]&t or q[i]+q[j]<12-k)
                               for i,j in cb(u,2) if J[i]>>j&1): continue
                        alts.append(t)
                    assert not alts
                    yield base,J,q

cases = []
for hm,w,W in [
    (24588,(2,0,0,4,5,2),(48,0,0,15,13,48)),
    (24588,(2,0,0,4,5,2),(33,0,0,30,28,33)),
    (24588,(3,0,0,3,3,4),(7,0,0,56,56,5)),
    (24588,(3,0,0,3,3,4),(14,0,0,49,49,12)),
    (1731,(2,4,5,2,2,0),(48,15,13,48,48,0)),
    (1731,(2,4,5,2,2,0),(33,30,28,33,33,0))]:
    q = (2,5,0,0,0,0)+tuple(x-y.bit_count() for x,y in zip(w,W))+(0,)
    cases.append((95,29,outside((2,1,0,0,0,0),adj(6,hm),W),q))

for base,J,jq in rooted94():
    print("94-side surviving rooted J",base,hex(mask(J)),jq,flush=True)
    for p,wl,wr in [(2,2,4),(2,3,3),(3,2,4),(4,2,4)]:
        H = tuple([3<<p]*p+[(1<<p)-1]*2+[0]*(4-p))
        for y in range(64):
            if y.bit_count()!=wl: continue
            W = (y,)*p+(63^y,)*2+(0,)*(4-p)
            cases.append((94,base,outside(J,H,W),jq+(0,)*7))

def cutcheck(base,g,q):
    if any(12-q[i]+g[i].bit_count()>18 for i in range(13)): return "degree"
    er=[0]*8192; qw=[0]*8192
    for t in range(1,8192):
        b=t&-t; u=t^b; i=b.bit_length()-1; k=t.bit_count()
        er[t]=er[u]+(u&g[i]).bit_count(); qw[t]=qw[u]+q[i]
        if er[t]<floor_red(k) or base+12*k-qw[t]+er[t]<floor_red(12+k): return "cut"
        if 2*er[t]==k*(k-1):
            if k>=5: return "K5"
            c=sum((g[j]&t)==t for j in range(13))
            if c+max(0,12-qw[t])>(0,18,12,5,0)[k]: return "common"
    assert er[-1]+base+156-sum(q)==212
    return "ok"

reps=[]; keys=[]; stats=Counter()
for a,base,g,q in cases:
    ans=cutcheck(base,g,q); stats[a,ans]+=1
    if ans!="ok": continue
    Q=nx.Graph()
    Q.add_nodes_from((i,{"q":q[i]}) for i in range(13))
    Q.add_edges_from((i,j) for i,j in cb(range(13),2) if g[i]>>j&1)
    if any(b==base and nx.is_isomorphic(Q,R,node_match=lambda x,y:x["q"]==y["q"])
           for b,R in keys): continue
    keys.append((base,Q)); reps.append((base,g,q))
print("212 cut tests",sorted(stats.items()),"weighted 13-side isomorphism classes",len(reps),
      [(b,hex(mask(g)),q) for b,g,q in reps],flush=True)

# Red status is a Boolean constant or a signed variable. An order
# comparison is a literal. L[f,b] detects some blue af with a<b;
# only f>b is queried. S[c,e] detects a blue cd with c<d<e.
# The strict F and C comparisons then prohibit exactly the AP6 middle.
class Instance:
    def __init__(self):
        self.p=IDPool(); self.one=self.p.id(); self.cnf=[[self.one]]
    def add(self,*lits):
        if self.one in lits: return
        c=set(lits); c.discard(-self.one)
        if any(-l in c for l in c): return
        self.cnf.append(sorted(c,key=lambda l:(abs(l),l)))
    def count(self,lits,bnd,eq):
        if bnd<0 or (eq and bnd>len(lits)): self.cnf.append([]); return
        if not eq and bnd>=len(lits): return
        if not lits: return
        op=CardEnc.equals if eq else CardEnc.atmost
        self.cnf.extend(op(lits=lits,bound=bnd,vpool=self.p,encoding=EncType.seqcounter).clauses)
    def order(self,R,twins):
        n=len(R); P=self.p; V=range(n)
        lt=[[0]*n for _ in V]
        for i,j in cb(V,2):
            lt[i][j]=P.id(); lt[j][i]=-lt[i][j]
        for a,b,c in cb(V,3):
            self.add(-lt[a][b],-lt[b][c],lt[a][c])
            self.add(lt[a][b],lt[b][c],-lt[a][c])
        for a,b in twins: self.add(lt[a][b])
        N=[tuple(j for j in V if j!=i and R[i][j]!=self.one) for i in V]
        L={}; S={}
        for i in V:
            for j in V:
                if i==j: continue
                L[i,j]=P.id(); S[i,j]=P.id()
                for z in N[i]:
                    if z==j: continue
                    self.add(R[i][z],-lt[z][j],L[i,j])
                    self.add(R[i][z],-lt[i][z],-lt[z][j],S[i,j])
        for i in V:
            for j in N[i]:
                outer=P.id()
                for f in N[i]:
                    if f!=j:
                        self.add(R[i][f],-lt[j][f],-L[f,i],outer)
                for c in N[j]:
                    if c!=i:
                        self.add(R[i][j],-lt[i][j],-outer,R[j][c],-lt[i][c],-S[c,j])
        return lt

def save_proof(label,I,proof):
    if not proof or proof[-1].strip()!="0": proof=list(proof)+["0"]
    cnftext="p cnf %d %d\n"%(I.p.top,len(I.cnf))+"".join(
        " ".join(map(str,c))+" 0\n" for c in I.cnf)
    prooftext="\n".join(proof)+"\n"
    for ext,text in [("cnf",cnftext),("drup",prooftext)]:
        (certdir/(label+"."+ext+".gz")).write_bytes(gzip.compress(text.encode(),mtime=0))
    adds=0
    with Solver(name="g3",bootstrap_with=I.cnf) as v:
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=v.propagate(assumptions=[-l for l in c])
            assert not ok,(label,adds,line)
            v.add_clause(c); adds+=1
    return adds,sha256(prooftext.encode()).hexdigest()[:20]

def solve(label,I,budget,lt=None,R=None):
    with Solver(name="g4",bootstrap_with=I.cnf,with_proof=True) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is False:
            cert=save_proof(label,I,s.get_proof())
            print(label,"UNSAT, checked DRUP",cert,flush=True)
        elif ans is None:
            print(label,"UNKNOWN at",s.accum_stats()["conflicts"],"conflicts",flush=True)
        elif lt is not None:
            m=set(s.get_model()); n=len(lt)
            order=sorted(range(n),key=lambda i:sum(lt[j][i] in m for j in range(n) if i!=j))
            red={(i,j) for i,j in cb(range(n),2) if R[order[i]][order[j]] in m}
            ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in cb(range(n),6))
            assert ap==0
            if n==25:
                k5=sum(all(p in red for p in cb(u,2)) for u in cb(range(n),5))
                dmax=max(sum(i in p for p in red) for i in range(n))
                assert (len(red),dmax,k5,ap)==(212,18,0,0)
                print("ORDERED MODEL",label,hex(sum(1<<k for k,p in enumerate(cb(range(n),2))
                                                    if p in red)),
                      "checked 53130 five-sets and 177100 six-sets",flush=True)
            else:
                print(label,"order exists",order,flush=True)
        return ans

def twinpairs(g,q):
    return [(i,j) for i,j in cb(range(len(g)),2)
            if q[i]==q[j] and (g[i]^g[j])&~((1<<i)|(1<<j))==0]

def fixed_R(I,g):
    return [[I.one if row>>j&1 else -I.one for j in range(len(g))] for row in g]

todo=[]
for k,(base,g,q) in enumerate(reps):
    I=Instance(); R=fixed_R(I,g)
    lt=I.order(R,twinpairs(g,(0,)*13))
    if solve("X%02d"%k,I,30000,lt,R) is not False: todo.append(k)

def build_full(base,g,q):
    assert base==29
    T=adj(12,2428119340757182272)
    I=Instance(); n=25; V=range(n)
    R=[[-I.one]*n for _ in V]
    for offset,G in [(0,T),(12,g)]:
        for i,j in cb(range(len(G)),2):
            R[i+offset][j+offset]=R[j+offset][i+offset]=I.one if G[i]>>j&1 else -I.one
    for j in range(13):
        for i in range(12):
            R[i][12+j]=R[12+j][i]=I.p.id() if q[j] else I.one
        if q[j]: I.count([-R[i][12+j] for i in range(12)],q[j],True)
    for i in V:
        row=[R[i][j] for j in V if j!=i]
        I.count([x for x in row if abs(x)!=I.one],18-row.count(I.one),False)
    # No red K5. At 212 every blue edge must also be blocked against
    # recolouring red, since the non-saturated 213 profiles were exhausted.
    blockers={(i,j):[] for i,j in cb(V,2) if R[i][j]!=I.one}
    freeblock=set()
    for u in cb(V,5):
        pairs=list(cb(u,2))
        r=[R[i][j] for i,j in pairs]
        blues=r.count(-I.one)
        if not blues: I.add(*[-x for x in r])
        if blues>=2: continue
        for h,pair in enumerate(pairs):
            if pair not in blockers or pair in freeblock: continue
            if blues and r[h]!=-I.one: continue
            needed=[x for j,x in enumerate(r) if j!=h and x!=I.one]
            if not needed: freeblock.add(pair); continue
            if len(needed)==1: v=needed[0]
            else:
                v=I.p.id()
                for x in needed: I.add(-v,x)
            blockers[pair].append(v)
    for (i,j),vs in blockers.items():
        if (i,j) not in freeblock: I.add(R[i][j],*vs)
    for u in cb(V,6):
        vals=[R[i][j] for i,j in cb(u,2)]
        if I.one not in vals: I.add(*vals)
    twins=twinpairs(T,(0,)*12)+[(12+i,12+j) for i,j in twinpairs(g,q)]
    return I,R,twins

for k in todo:
    if time.monotonic()-start>235:
        print("not started: full cases from",k,flush=True); break
    I,R,twins=build_full(*reps[k])
    if solve("unordered%02d"%k,I,5000) is False: continue
    lt=I.order(R,twins)
    if solve("ordered%02d"%k,I,12000,lt,R) is True: break
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
