```python
from itertools import combinations as cb, permutations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import gzip, json, time
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-94-link-cross-",dir="."))
print("artifacts",dest,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1:
            g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)

corehex="""7f83f1e7e6fcff3791f963fc3ff0dfe181fe0
7fbc0fe1e3f1bfe7fc7f33f980fe7e2f1ff00
7fbc0fe1fcfe3c47fcffcbfe40ff1e3c3e3e0
7fbc0fe1fcfe3c7f88ffc7fe2ff89e3d01fe0
7fbc0fe3e1febfa7fa7fa3fd00ff1e2e3e31c
7fbcf1e01ff7bfe7fe7fe3c600ff3fc85f0c4
3f0c6e3c9cde6bf5feb7333fe1ff85ff0837f0
3f7071dc5c6e3f8f7f1ff1bff0ffc03b79fb80
3f7071dc5fcfe38c71fffcbfe4ff903bd1c3e1
3f7071dc7c6e2ffcff97f93fb0fec03bc7c3b8
3f707e3c43be3bfe71e7f37f9afe683be1fb01
3f707e3c43bfe7f97f27fc3fe0e3f83b8dc371""".split()
cores=[adj(18,int(m,16)) for m in corehex]
data=[(608,(0,0,3,4,0,0)),(608,(0,1,2,4,0,0)),(608,(0,1,3,3,0,0)),
      (608,(0,2,2,3,0,0)),(1731,(0,2,2,0,0,0)),(1763,(0,1,2,0,0,0)),
      (3811,(0,1,1,0,0,0)),(5832,(0,0,0,2,2,0)),(15768,(0,0,0,0,1,1)),
      (16412,(3,0,0,0,0,3)),(16412,(3,0,0,0,1,2)),(22216,(0,0,0,2,1,0)),
      (24588,(0,0,0,3,3,0)),(24588,(1,0,0,2,2,1)),(24604,(2,0,0,0,0,3)),
      (29248,(0,0,0,2,0,3)),(29248,(0,0,0,2,1,2)),(30992,(0,0,0,0,3,1)),
      (30992,(0,0,0,1,2,1)),(32152,(0,0,0,0,0,1))]
links=[(adj(6,h),z) for h,z in data]
pairs6=list(cb(range(6),2))
# For each eligible link, all labelled assignments of its six
# neighbours' deficits and of its fifteen internal edge colours.
labelled=[]
for H,z in links:
    labelled.append(sorted({(sum(1<<k for k,(i,j) in enumerate(pairs6) if H[p[i]]>>p[j]&1),
                             tuple(z[j] for j in p)) for p in permutations(range(6))}))
@lru_cache(maxsize=80000)
def decorations(s,red,blue,fixed):
    return sorted({(m,d) for ls in labelled[s:] for m,d in ls
                   if m&red==red and not m&blue and all(d[i]==v for i,v in fixed)})

class Form:
    def __init__(self):
        self.P=IDPool(); self.one=self.P.id(); self.C=[[self.one]]
    def add(self,*lits):
        u=set(lits)
        if self.one in u or any(-x in u for x in u): return
        u.discard(-self.one)
        self.C.append(sorted(u,key=lambda x:(abs(x),x)))
    def bound(self,ls,k):
        ls=list(ls); k-=ls.count(self.one); ls=[x for x in ls if abs(x)!=self.one]
        if k<0: self.C.append([]); return
        if k>=len(ls): return
        if not k:
            for x in ls: self.add(-x)
        else:
            self.C+=CardEnc.atmost(lits=ls,bound=k,vpool=self.P,encoding=EncType.seqcounter).clauses
    def exact(self,ls,k):
        self.bound(ls,k); self.bound([-x for x in ls],len(ls)-k)
    def predicate(self,ls):
        u=tuple(sorted(set(ls)-{self.one}))
        if -self.one in u or any(-x in u for x in u): return -self.one
        if not u: return self.one
        if len(u)==1: return u[0]
        b=self.P.id()
        for x in u: self.add(-b,x)
        return b

def setup(A,s):
    H,z=links[s]; w=[z[i]+H[i].bit_count() for i in range(6)]
    I=Form(); one=I.one; V=range(25)
    # B is blue. The core is 0..17, outsiders 18..23, pivot 24.
    B=[[-one]*25 for _ in V]
    for i,j in cb(V,2):
        if j<18: b=-one if A[i]>>j&1 else one
        elif j==24: b=one if i>=18 else -one
        elif i>=18: b=-one if H[i-18]>>(j-18)&1 else one
        else: b=I.P.id()
        B[i][j]=B[j][i]=b
    for j in range(6): I.exact([B[i][18+j] for i in range(18)],w[j])
    # Deficit at a core vertex is determined by its entire six-bit row.
    # Share deficit indicators between secondary-link constraints.
    indicators={}; rows=[]
    for i in range(18):
        row={}
        for t in range(64):
            if any(t>>j&1 and not w[j] for j in range(6)): continue
            v=11-A[i].bit_count()+t.bit_count()
            if v<0: continue
            if any(not(t&h) for h in (sum(1<<j for j in u) for u in cb(range(6),4)
                                       if all(H[j]>>k&1 for j,k in cb(u,2)))): continue
            y=I.P.id(); row[t]=y
            for j in range(6): I.add(-y,B[i][18+j] if t>>j&1 else -B[i][18+j])
        I.add(*row.values()); rows.append(row)
        for v in range(12):
            lits=[y for t,y in row.items() if 11-A[i].bit_count()+t.bit_count()==v]
            if not lits: continue
            u=indicators[i,v]=I.P.id()
            I.add(-u,*lits)
            for y in lits: I.add(-y,u)
    def validstar(guard,vs):
        assert len(vs)==6
        red=blue=0; undef=[]
        for k,(a,b) in enumerate(pairs6):
            v=B[vs[a]][vs[b]]
            if v==-one: red|=1<<k
            elif v==one: blue|=1<<k
            else: undef.append((k,v))
        fixed=tuple((j,z[v-18] if v<24 else 0) for j,v in enumerate(vs) if v>=18)
        opts=[]
        for m,d in decorations(s,red,blue,fixed):
            ls=[indicators.get((v,d[j]),-one) for j,v in enumerate(vs) if v<18]
            if -one in ls: continue
            ls.extend(-v if m>>k&1 else v for k,v in undef)
            opts.append(I.predicate(ls))
        I.add(-guard,*opts)
    # Crucially, enforce the same list of 94-edge link types at every
    # degree-18 vertex of the fixed core, not just at the root.
    for i,row in enumerate(rows):
        for t,y in row.items():
            if 11-A[i].bit_count()+t.bit_count(): continue
            vs=[j for j in range(18) if j!=i and not A[i]>>j&1]+[18+j for j in bits(t)]
            validstar(y,vs)
    # For a regular outsider of width <=2, also enforce its exact link.
    for j in range(6):
        if z[j] or not 1<=w[j]<=2: continue
        fixed=[24]+[18+i for i in range(6) if i!=j and not H[j]>>i&1]
        picks=[]
        for u in cb(range(18),w[j]):
            y=I.P.id(); picks.append(y)
            for i in u: I.add(-y,B[i][18+j])
            validstar(y,fixed+list(u))
        I.add(*picks)
    # For a core red pair, its common-red neighbourhood in the whole
    # graph has size at most 12. Test this exactly on the row masks.
    for i,j in cb(range(18),2):
        if not A[i]>>j&1: continue
        need=(A[i]&A[j]).bit_count()-5
        if need>0:
            for t,y in rows[i].items():
                if t.bit_count()>=need: continue
                I.add(-y,*[u for b,u in rows[j].items() if (b|t).bit_count()>=need])
    clA={k:[u for u in cb(range(18),k) if all(A[i]>>j&1 for i,j in cb(u,2))] for k in (1,2,3)}
    clH={k:[u for u in cb(range(6),k) if all(H[i]>>j&1 for i,j in cb(u,2))] for k in (2,3,4)}
    for k,us in clA.items():
        for u in us:
            for v in clH[5-k]: I.add(*[B[i][18+j] for i in u for j in v])
    # Among core red triangles, the fixed common red pivot and any
    # common red outsiders must form a red-independent set of size <=5.
    # At least two distinct outsiders must therefore be hit by blue.
    for u in clA[3]:
        for j in range(6): I.add(*[B[i][18+k] for i in u for k in range(6) if k!=j])
    return I,B

def order(I,B,A,s):
    n=25; V=range(n); one=I.one; lt=[[0]*n for _ in V]
    for i,j in cb(V,2): lt[i][j]=I.P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        I.add(-lt[i][j],-lt[j][k],lt[i][k]); I.add(lt[i][j],lt[j][k],-lt[i][k])
    H,z=links[s]
    for g,off in ((A,0),(H,18)):
        for i,j in cb(range(len(g)),2):
            if (off==0 or z[i]==z[j]) and not (g[i]^g[j])&~((1<<i)|(1<<j)):
                I.add(lt[i+off][j+off])
    N=[tuple(j for j in V if i!=j and B[i][j]!=-one) for i in V]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=I.P.id(); S[i,j]=I.P.id()
            for a in N[i]:
                if a==j: continue
                I.add(-B[i][a],-lt[a][j],L[i,j])
                I.add(-B[i][a],-lt[i][a],-lt[a][j],S[i,j])
    for i in V:
        for j in N[i]:
            F=I.P.id()
            for f in N[i]:
                if f!=j: I.add(-B[i][f],-lt[j][f],-L[f,i],F)
            for c in N[j]:
                if c!=i: I.add(-B[i][j],-lt[i][j],-F,-B[j][c],-lt[i][c],-S[c,j])
    return lt

def solve(label,I,B,lt,budget):
    with Solver(name="g4",bootstrap_with=I.C,with_proof=True) as q:
        q.conf_budget(budget); ans=q.solve_limited()
        if ans is None: return "unknown",q.accum_stats()["conflicts"]
        if ans:
            if lt is None: return "unordered SAT",0
            m=set(q.get_model()); V=range(25)
            o=sorted(V,key=lambda i:sum(lt[j][i] in m for j in V if i!=j))
            red={p for p in cb(V,2) if B[o[p[0]]][o[p[1]]] not in m}
            k=sum(all(p in red for p in cb(t,2)) for t in cb(V,5))
            ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in cb(V,6))
            assert (len(red),max(sum(i in p for p in red) for i in V),k,ap)==(210,18,0,0)
            return "MODEL",hex(sum(1<<k for k,p in enumerate(cb(V,2)) if p in red))
        proof=list(q.get_proof() or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    adds=0
    with Solver(name="g3",bootstrap_with=I.C) as v:
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c]); assert not ok,(label,adds)
            v.add_clause(c); adds+=1
    raw=("\n".join(proof)+"\n").encode()
    dim=("p cnf %d %d\n"%(I.P.top,len(I.C))+"".join(" ".join(map(str,c))+" 0\n" for c in I.C)).encode()
    for ext,buf in (("cnf",dim),("drup",raw)):
        (dest/(label+"."+ext+".gz")).write_bytes(gzip.compress(buf,compresslevel=1,mtime=0))
    return "UNSAT",adds

# Type 19 as the minimum already has a checked contradiction (turn 12).
# Other minimum choices must be paired with each of the twelve cores.
stats=Counter(); additions=Counter(); pending=[]; done=[]; model=False
jobs=[(i,s) for s in reversed(range(19)) for i in range(12)]
for ix,(i,s) in enumerate(jobs):
    if time.monotonic()-start>265:
        pending+=jobs[ix:]; break
    I,B=setup(cores[i],s); label="C%02d_L%02d"%(i,s)
    u,ud=solve(label+"_u",I,B,None,2800)
    if u=="UNSAT":
        done.append((i,s,"u",ud)); stats["unordered UNSAT"]+=1; additions["unordered"]+=ud
    else:
        lt=order(I,B,cores[i],s)
        st,a=solve(label+"_o",I,B,lt,13500)
        if st=="UNSAT":
            done.append((i,s,"o",a)); stats["ordered UNSAT"]+=1; additions["ordered"]+=a
        elif st=="MODEL":
            print("verified model, 0/53130 K5 and 0/177100 AP6",label,a,flush=True)
            model=True; break
        else: pending.append((i,s)); stats["unknown"]+=1
    if (ix+1)%12==0:
        print("through minimum link",s,dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)
raw=json.dumps(done,separators=(",",":")).encode()
(dest/"closed.json").write_bytes(raw)
print("degree-18 residual core/link census",dict(stats),"proof additions",dict(additions),
      "closed manifest",sha256(raw).hexdigest(),"model",model,"pending",len(pending),pending,
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
