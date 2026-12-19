```python
from itertools import combinations as cb
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from threading import Timer
import gzip, json, time
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-peel-replay-",dir="."))
print("artifacts",dest,flush=True)

def floorred(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

# Recheck R(4,6)<=19. A triangle-free red neighbourhood has size
# <=12 (density at 13 versus maximum degree five), and on 12 it
# has <=29 edges (30 forces 5-regularity; a shortest odd cycle of
# length g has degree sum <=24, and bipartite gives a blue K6).
# At 19, 105 edges force a degree-12 pivot.
bounds=[]
for G in nx.graph_atlas_g():
    if len(G)!=6: continue
    G=nx.convert_node_labels_to_integers(G)
    if any(all(G.has_edge(*p) for p in cb(s,2)) for s in cb(range(6),4)): continue
    h=G.number_of_edges()
    if any(sum(G.has_edge(*p) for p in cb(u,2))<floorred(len(u)+1)
           for k in range(1,7) for u in cb(range(6),k)): continue
    dp=[0]*64
    for k in (1,2,3):
        for u in cb(range(6),k):
            if not all(G.has_edge(*p) for p in cb(u,2)): continue
            common=sum(all(G.has_edge(i,j) for i in u) for j in range(6))
            lo=max(sum(G.degree(i) for i in u),12+common-(0,12,5,0)[k])
            t=sum(1<<i for i in u)
            for v in range(64):
                if v&t==t: dp[v]=max(dp[v],lo+dp[v^t])
    bounds.append(12+29+72+h-dp[-1])
print("19-vertex pivot bound, H shapes and upper bound",len(bounds),max(bounds),flush=True)
assert max(bounds)<105

class Form:
    def __init__(self):
        self.P=IDPool(); self.one=self.P.id(); self.C=[[self.one]]
    def add(self,*ls):
        u=set(ls)
        if self.one in u or any(-x in u for x in u): return
        u.discard(-self.one)
        self.C.append(sorted(u,key=lambda x:(abs(x),x)))
    def OR(self,ls):
        u=set(ls)
        if self.one in u or any(-x in u for x in u): return self.one
        u.discard(-self.one)
        if not u: return -self.one
        if len(u)==1: return u.pop()
        y=self.P.id()
        self.add(-y,*u)
        for x in sorted(u): self.add(-x,y)
        return y
    def AND(self,ls):
        return -self.OR([-x for x in ls])
    def atmost(self,ls,k):
        ls=list(ls); k-=ls.count(self.one); ls=[x for x in ls if abs(x)!=self.one]
        if k<0: self.add(); return
        if k<len(ls):
            self.C+=CardEnc.atmost(lits=ls,bound=k,vpool=self.P,encoding=EncType.seqcounter).clauses
    def lowerflags(self,ls,upto):
        # One-way totalizer outputs: each real threshold crossing forces
        # its flag. Upper bounds on such flags are therefore sound.
        with ITotalizer(lits=ls,ubound=upto-1,top_id=self.P.top) as t:
            self.C+=t.cnf.clauses
            self.P.top=t.top_id
            return list(t.rhs)

def construct(n):
    I=Form(); V=range(n); E=list(cb(V,2)); B={p:I.P.id() for p in E}
    def layers(inner):
        # pref is a genuine path prefix (suffix for inner), not the
        # peeling residual. A path prefix need NOT survive every peel.
        pref=dict(B); residual=dict(B)
        witness=[{p:I.one for p in E}]
        slots=[]; names=[]
        for k in range(1,5):
            iscol=(k%2==1) != inner
            lo=k//2; hi=n-1-(k-1)//2
            for v in V:
                row=[p for p in E if p[int(iscol)]==v]
                if (not inner and not iscol) or (inner and iscol): row.reverse()
                # Front: min earlier in a column, max later in a row.
                # Inner: min later in a row, max earlier in a column.
                if k==1 and v==0: pass
                if v==0:
                    newp={}; newr={}; w={}
                a=b=-I.one
                for p in row:
                    w[p]=a
                    newp[p]=I.AND((B[p],a))
                    newr[p]=I.AND((residual[p],b))
                    a=I.OR((a,pref[p])); b=I.OR((b,residual[p]))
                valid=(v>=k if iscol else v<n-k) if inner else (
                    lo<v<=hi if iscol else lo<=v<hi)
                if valid:
                    slots.append(b); names.append((k,v))
                else: I.add(-b)
            witness.append(w); pref=newp; residual=newr
        for p in E: I.add(-residual[p])
        return witness,slots,names
    F,fo,fn=layers(False); C,co,cn=layers(True)
    for p in E: I.add(-B[p],-F[2][p],-C[2][p])
    return I,B,F,C,fo,co,fn,cn

def checkproof(tag,I,proof):
    proof=list(proof or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    with Solver(name="g3",bootstrap_with=I.C) as v:
        adds=0
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-z for z in c]); assert not ok,(tag,adds,line)
            v.add_clause(c); adds+=1
    raw=("\n".join(proof)+"\n").encode()
    dim=("p cnf %d %d\n"%(I.P.top,len(I.C))+"".join(" ".join(map(str,c))+" 0\n" for c in I.C)).encode()
    for ext,buf in (("drup",raw),("cnf",dim)):
        (dest/(tag+"."+ext+".gz")).write_bytes(gzip.compress(buf,compresslevel=1,mtime=0))
    return adds,sha256(raw).hexdigest()[:16]

# Independent small exhaustive audit of both peeling directions, including
# the sole-red-edge predicate on NON-blue edges. No Ramsey upper bound is
# assumed by this test.
def plain(n,mask):
    E=list(cb(range(n),2)); B={p for b,p in enumerate(E) if mask>>b&1}
    def side(inner):
        w=[set(E)]; pref=B; residual=B; occupied=0
        for k in range(1,5):
            col=(k%2==1)!=inner
            groups=[[p for p in E if p[int(col)]==v] for v in range(n)]
            wp=set(); rr=set()
            for row in groups:
                if (not inner and not col) or (inner and col): row.reverse()
                a=b=False
                for p in row:
                    if a: wp.add(p)
                    if b and p in residual: rr.add(p)
                    a|=p in pref; b|=p in residual
                occupied+=b
            w.append(wp); pref=B&wp; residual=rr
        return w,occupied,len(residual)
    f,fo,fr=side(False); c,co,cr=side(True)
    assert fo+fr==co+cr==len(B)
    mid=B&f[2]&c[2]
    if mid: return False,None
    assert fr==cr==0
    blocked={p for p in E if p not in B and any(p in f[k] and p in c[4-k] for k in range(5))}
    return True,blocked

E6=list(cb(range(6),2))
path={(0,5),(1,5),(1,4),(2,4),(2,3)}
# All 32 restrictions to the five target edges; vary the irrelevant
# edges independently in a deterministic sample as well.
for extra in (0,1,37,151,511,1023):
    for m in range(32):
        b={p for k,p in enumerate(sorted(path)) if m>>k&1}
        b.update(p for k,p in enumerate(sorted(set(E6)-path)) if extra>>k&1)
        ok,blocked=plain(6,sum(1<<k for k,p in enumerate(E6) if p in b))
        assert ok==(len(path-b)>0)
        if ok: assert blocked==(path-b if len(path-b)==1 else set())
print("two-direction audit: 192 colourings, exact sole-red and middle tests agree",flush=True)

# Replay the 211 reduction using a different CNF. An AP6-free graph
# with 89 blue edges has one unoccupied slot in EACH decomposition:
# each nonempty slot deletes exactly one edge, and nothing survives
# four rounds. A red edge is blocked iff it satisfies the two genuine
# path-extension tests for some position k=0,...,4 in the path.
I,B,F,C,fo,co,fn,cn=construct(25); E=list(B); V=range(25)
assert len(fo)==len(co)==90
for p in E:
    I.add(B[p],*[I.AND((F[k][p],C[4-k][p])) for k in range(5)])
I.atmost([-x for x in co],1); I.add(*[-x for x in co])
base=len(I.C); closed=[]; pending=[]; sample=None
for i in range(90):
    if time.monotonic()-start>110:
        pending+=list(range(i,90)); break
    I.C[base:]=[[-b if j==i else b] for j,b in enumerate(fo)]
    with Solver(name="g4",bootstrap_with=I.C,with_proof=True) as q:
        q.conf_budget(25000); ans=q.solve_limited()
        if ans is False: closed.append((i,*checkproof("vac%02d"%i,I,q.get_proof())))
        elif ans is None: pending.append(i)
        else:
            mod=set(q.get_model()); blue={p for p,x in B.items() if x in mod}
            bm=sum(1<<k for k,p in enumerate(E) if p in blue)
            ok,bl=plain(25,bm)
            assert ok and len(blue)==89 and len(bl)==211
            # Validate the alleged blocking witnesses directly, including
            # every six-subset, independently of the two scans.
            sole=set(); ap=0
            for a,b,c,d,e,f in cb(V,6):
                missing={(a,f),(b,f),(b,e),(c,e),(c,d)}-blue
                if not missing: ap+=1
                if len(missing)==1: sole.update(missing)
            assert not ap and sole==bl
            sample=hex(((1<<300)-1)^bm); break
print("211 all-red-blocked: front slots UNSAT",len(closed),"of 90; checked additions",
      sum(r[1] for r in closed),"unknown/not run",pending,"countermodel",sample,
      "digest",sha256(str(closed).encode()).hexdigest(),"elapsed",round(time.monotonic()-start,1),flush=True)

# Independently test the still-critical degree-17 dependency for BOTH
# 210 and 212, in ordered vertex coordinates (no root template needed).
# At most five irregular vertices exist. If two regular vertices form
# a red pair with 12 common red neighbours, that triangle-free 12-side
# contains a regular red edge: >=7 regular vertices cannot all be blue.
# These four regular vertices give exactly the rooted 12-side excluded
# in turns 16/18. Thus every regular red pair has <=11 common red,
# equivalently <=2 common blue neighbours. On arbitrary red pairs the
# unconditional bound is 12 common red.
def deg17(e):
    I,B,F,C,fo,co,fn,cn=construct(25); E=list(B); V=range(25)
    vac=e-210; D=425-2*e
    for slots in (fo,co):
        if not vac:
            for s in slots: I.add(s)
        else:
            I.atmost([-s for s in slots],vac)
            I.atmost(slots,len(slots)-vac)
    for u in cb(V,5): I.add(*[B[p] for p in cb(u,2)])
    at=lambda i,j:B[min(i,j),max(i,j)]
    df=[]
    for i in V:
        row=[at(i,j) for j in V if i!=j]
        I.atmost([-x for x in row],17)
        fl=I.lowerflags(row,7+D+1)
        I.add(-fl[7+D])
        df.append(fl[7:7+D])
    I.atmost([x for ds in df for x in ds],D)
    # Exact global surplus forces all degree flags through 7+D to
    # equal the true threshold, despite one-way totalizer outputs.
    for i,j in E:
        common=[I.AND((at(i,v),at(j,v))) for v in V if v not in (i,j)]
        fl=I.lowerflags(common,min(23,4+D))
        I.add(B[i,j],df[i][0],df[j][0],-fl[2])
        for di in range(D+1):
            for dj in range(D+1-di):
                escape=([df[i][di]] if di<D else [])+([df[j][dj]] if dj<D else [])
                I.add(B[i,j],*escape,-fl[3+di+dj])
    return I,B,df

for e in (212,210):
    if time.monotonic()-start>263: break
    I,B,df=deg17(e); base=len(I.C); E=list(B); results=[]
    # e=212 has one irregular vertex. Split by its ordered position.
    # e=210: split by FIRST irregular position, which is exhaustive
    # and does not presume that the other deficits are single units.
    for i in range(25):
        if time.monotonic()-start>270: break
        I.C[base:]=[[df[i][0]]]+[[-df[j][0]] for j in range(i)]
        with Solver(name="g4",bootstrap_with=I.C,with_proof=True) as q:
            timer=Timer(1.6 if e==212 else 2.0,q.interrupt); timer.start()
            try: ans=q.solve_limited(expect_interrupt=True)
            finally: timer.cancel(); timer.join()
            if ans is False:
                results.append((i,"UNSAT",*checkproof("d17_%d_v%d"%(e,i),I,q.get_proof())))
            elif ans is None: results.append((i,"UNKNOWN",q.accum_stats()["conflicts"]))
            else:
                m=set(q.get_model()); red={p for p,v in B.items() if v not in m}
                k=sum(all(p in red for p in cb(u,2)) for u in cb(V,5))
                ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e1),(c,e1),(c,d)))
                       for a,b,c,d,e1,f in cb(V,6))
                assert (len(red),max(sum(i in p for p in red) for i in V),k,ap)==(e,17,0,0)
                results.append((i,"MODEL",hex(sum(1<<k for k,p in enumerate(E) if p in red))))
                break
    print("d17",e,"by first irregular position",dict(Counter(r[1] for r in results)),
          "certified cases/models",[r for r in results if r[1]!="UNKNOWN"],
          "not started",25-len(results),"elapsed",round(time.monotonic()-start,1),flush=True)
```
