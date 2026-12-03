```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc
from pysat.formula import IDPool

# Self-contained. Search the flexible family, which includes the fixed one.
# P: out=3, Q: in=3, R: both >=4; no private (3,3).
# The private heavy forest has p+q+2r=10+r vertices (split R).
# A component can meet only one terminal port: otherwise two copies
# give a cycle, or the same port already gives a cycle in one copy.
# With f unported components, the number of real heavy arcs is h=10+r-f.
# Let O,I be total real terminal out/in incidences. Degree sums imply
# h >= q+4r+ell+O and h >= p+4r+ell+I, ell=#P->Q.
# Since O,I>=3, this excludes r>0.
profiles=[(p,10-p-r,r) for p in range(11) for r in range(11-p)
          if p<=10-p-r and max(p,10-p-r)+3*r<=7]
assert profiles==[(3,7,0),(4,6,0),(5,5,0)]

# Across the cut entering Q there are at least 3 arcs (an arc cut of
# size <=2 can be covered on the outside, leaving outside vertices).
# Hence ell+O-a>=3, where a=#T->P. Dually ell+I-b>=3, b=#Q->T.
# Thus a<=7-q-f and b<=7-p-f. Do not shard by ell: all values are
# included in the same CNF. Do not use any leaf or subtree-size pruning.
trees={1:[()]}
def bags(cat,n,start=0):
    if n==0:
        yield (); return
    for i in range(start,len(cat)):
        m,t=cat[i]
        if m>n: break
        for tail in bags(cat,n-m,i): yield (t,)+tail
for n in range(2,11):
    trees[n]=list(bags([(m,t) for m in range(1,n) for t in trees[m]],n-1))
@lru_cache(None)
def bip(t): return (1+sum(bip(s)[1] for s in t),sum(bip(s)[0] for s in t))
def inventory(p,q):
    cat=[]
    for n in range(1,11):
        for t in trees[n]:
            for c in (0,1):
                u,v=bip(t)[::-1] if c else bip(t)
                if u<=p and v<=q:
                    for m in (0,1): cat.append((n,u,v,c,m,t))
    def rec(i,p,q,f,a,b):
        if f+a+b==0:
            if p==q==0: yield ()
            return
        for j in range(i,len(cat)):
            n,u,v,c,m,t=cat[j]
            if n>p+q-(f+a+b-1): break
            if u>p or v>q or (not m and not f) or (m and not (b if c else a)): continue
            for tail in rec(j,p-u,q-v,f-(1-m),a-int(m and not c),b-int(m and c)):
                yield ((c,m,t),)+tail
    for f in range(8-q):
        for a in range(8-q-f):
            for b in range(8-p-f):
                if p==q and a>b: continue
                for F in rec(0,p,q,f,a,b): yield (p,q,f,a,b),F

def decode(p,F):
    nxt=[0,p]; par={}; kids={}
    def walk(c,t,w):
        v=nxt[c]; nxt[c]+=1; par[v]=w
        kids[v]=[walk(1-c,s,v) for s in t]
        return v
    for c,m,t in F: walk(c,t,10 if m else -1)
    return par,kids

def make(k,F):
    p,q,f,a,b=k; par,kids=decode(p,F); ids=IDPool()
    P=range(p); Q=range(p,10); T=range(10,13); V=range(13)
    H={(max(v,w),min(v,w)) for v,w in par.items() if 0<=w<10}
    A={}
    for i in V:
        for j in V:
            if i==j or min(i,j)>=10: continue
            if i in Q and j in P and (i,j) not in H: continue
            if i in T and j in P and par[j]!=10: continue
            if i in Q and j in T and par[i]!=10: continue
            A[i,j]=ids.id()
    C=[[A[e]] for e in sorted(H)]
    def at(l,d):
        if d<0: C.append([])
        elif d<len(l):
            C.extend(CardEnc.atmost(lits=l,bound=d,vpool=ids).clauses)
    def atleast(l,d): at([-x for x in l],len(l)-d)
    def eq(l,d): at(l,d); atleast(l,d)
    for v in V:
        row=[x for (i,j),x in A.items() if i==v]
        col=[x for (i,j),x in A.items() if j==v]
        if v in P: eq(row,3); atleast(col,4)
        elif v in Q: eq(col,3); atleast(row,4)
        else: C.extend([row,col])
    for v in range(10):
        if par[v]==10: eq([A[t,v] if v in P else A[v,t] for t in T],1)

    # In a local witness, surviving terminals are on the same side.
    # Its private side is owned by that endpoint. If an endpoint owned
    # two edges, their opposite sides in the assembly would both contain
    # every private vertex of the other copies, violating Lemma 2.1.
    # Therefore owners point towards a unique root or terminal port.
    U={}; S={}
    for v in range(10):
        w=par[v]
        if w<0: continue
        u=U[v]=[ids.id() for _ in range(10)]
        s=S[v]=[ids.id() for _ in V]
        C.append([u[v]]); at(s,2)
        for i in range(10): C.append([-u[i],-s[i]])
        if w<10: C.extend([[-u[w]],[-s[w]]])
        for (i,j),x in A.items():
            if v in P: i,j=j,i
            if i>=10: continue
            if i==v and (j==w if w<10 else j>=10):
                if j>=10: C.append([-x,-s[j]])
            else:
                C.append([-u[i],-x,s[j]]+([u[j]] if j<10 else []))
    # Disjoint sides at a common endpoint. For a child and the edge
    # owned by its parent, the child's private side avoids the parent's
    # opposite side, hence lies in its private side or separator.
    for v in range(10):
        for i,j in combinations(kids[v],2):
            for z in range(10): C.append([-U[i][z],-U[j][z]])
        if v in U:
            for i in kids[v]:
                for z in range(10): C.append([-U[i][z],U[v][z],S[v][z]])
    return A,C

def deletions(n):
    return [sum(1<<i for i in s) for d in (0,1,2) for s in combinations(range(n),d)]
def rows(E,n):
    R=[0]*n; B=[0]*n
    for i,j in E:
        assert i!=j and not R[i]>>j&1
        R[i]|=1<<j; B[j]|=1<<i
    return R,B
def reach(R,root,L):
    seen=fr=root
    while fr:
        x=fr&-fr; fr-=x
        new=R[x.bit_length()-1]&L&~seen
        fr|=new; seen|=new
    return seen
virt=[(i,j) for i in range(10,13) for j in range(10,13) if i!=j]
D13=deletions(13)
def badcut(E):
    for virtual in (True,False):
        R,B=rows(E+(virt if virtual else []),13)
        for s in D13:
            if not virtual and s&1023: continue
            L=8191^s; target=L if virtual else (L&7168)
            root=target&-target
            X=reach(R,root,L)
            if target&~X: return X,L^X
            Y=reach(B,root,L)
            if target&~Y: return L^Y,Y

def certify(n,E,required):
    R,B=rows(E,n); allv=(1<<n)-1; ds=deletions(n)
    for s in ds:
        L=allv^s; root=L&-L
        assert reach(R,root,L)==reach(B,root,L)==L
    W={}
    for i,j in required:
        R[i]^=1<<j
        for s in ds:
            if not s&((1<<i)|(1<<j)) and not reach(R,1<<i,allv^s)&(1<<j):
                W[i,j]=s; break
        R[i]^=1<<j
    assert len(W)==len(required)
    return len(ds),Counter((r.bit_count(),b.bit_count()) for r,b in zip(R,B)),sorted(W.items())

def checkproof(C,proof,digest):
    count=0
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if line.startswith("d "): continue
            cl=list(map(int,line.split()))
            assert cl.pop()==0
            ok,_=ck.propagate(assumptions=[-x for x in cl])
            assert not ok, ("non-RUP",cl)
            digest.update((" ".join(map(str,cl))+" 0\n").encode())
            ck.add_clause(cl); count+=1
            if not cl: break
    return count

def run(k,F,digest):
    A,C=make(k,F); lazy=0
    with Glucose4(bootstrap_with=C,with_proof=True) as db:
        while True:
            db.conf_budget(90000)
            sat=db.solve_limited()
            if sat is None: return "UNKNOWN",lazy,0
            if not sat:
                digest.update(repr((k,F)).encode())
                digest.update(sha256(repr(C).encode()).digest())
                return "UNSAT",lazy,checkproof(C,db.get_proof(),digest)
            model=set(db.get_model())
            E=[e for e,x in A.items() if x in model]
            cut=badcut(E)
            if cut is not None:
                X,Y=cut
                clause=[x for (i,j),x in A.items() if X>>i&1 and Y>>j&1]
                C.append(clause); db.add_clause(clause); lazy+=1
                continue
            def embed(i,j): return i+10*j if i<10 else i+30
            full=[(embed(u,j),embed(v,j)) for j in range(4) for u,v in E]
            print("CANDIDATE",k,F,E,"local",certify(13,E+virt,E),flush=True)
            result=certify(43,full,full)
            assert result[0]==947 and (3,3) not in result[1]
            print("global",result,flush=True)
            return "CANDIDATE",lazy,0

start=monotonic()
cases=[c for p,q,r in profiles for c in inventory(p,q)]
counts=Counter(k[:3] for k,F in cases)
print("unpruned inventory; ell not sharded",len(cases),sorted(counts.items()),flush=True)
digest=sha256(); stats=Counter(); unknown=[]; total_lazy=total_rup=0; last=None; done=0
for j,(k,F) in enumerate(cases):
    if k[:3]!=last:
        print("starting",k[:3],"at",j,"seconds",round(monotonic()-start,1),flush=True)
        last=k[:3]
    if monotonic()-start>242: break
    status,lazy,rup=run(k,F,digest)
    stats[k[:3],status]+=1; total_lazy+=lazy; total_rup+=rup; done=j+1
    if status=="UNKNOWN": unknown.append(j)
    if status=="CANDIDATE": break
print("completed prefix",done,"/",len(cases),"outcomes",sorted(stats.items()),
      "unknown indices",unknown,"lazy cuts",total_lazy,"checked RUP additions",total_rup,
      "stream SHA256",digest.hexdigest(),"seconds",round(monotonic()-start,2),flush=True)
```
