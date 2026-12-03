```python
from pathlib import Path
from tempfile import mkdtemp
work = Path(mkdtemp(prefix="terminal13_"))
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool
import hashlib

# An owned edge has its private witness side at the owner (X for Q,
# Y for P). Two edges cannot have the same owner: the opposite sides
# would both contain every outside private vertex and violate disjointness
# at their common endpoint in the assembly. Root each private heavy tree
# at its unowned vertex or at its unique attachment to a terminal port.
trees={1:[()]}
def bags(items,left,start=0):
    if left==0:
        yield (); return
    for i in range(start,len(items)):
        s,t=items[i]
        if s>left: break
        for rest in bags(items,left-s,i): yield (t,)+rest
for n in range(2,11):
    trees[n]=list(bags([(s,t) for s in range(1,n) for t in trees[s]],n-1))
@lru_cache(None)
def parts(t): return (1+sum(parts(c)[1] for c in t),sum(parts(c)[0] for c in t))
def forestgen(p,q,f,a,b):
    cat=[]
    for n in range(1,p+q+1):
        for t in trees[n]:
            for c in (0,1):
                u,v=parts(t)[::1 if not c else -1]
                if u<=p and v<=q:
                    for m in (0,1): cat.append((n,u,v,c,m,t))
    def go(start,p,q,f,a,b):
        if f+a+b==0:
            if p==q==0: yield ()
            return
        for i in range(start,len(cat)):
            n,u,v,c,m,t=cat[i]
            if n>p+q-(f+a+b-1): break
            if u>p or v>q or (not m and not f) or (m and not (b if c else a)): continue
            for rest in go(i,p-u,q-v,f-(1-m),a-int(m and not c),b-int(m and c)):
                yield ((c,m,t),)+rest
    yield from go(0,p,q,f,a,b)
def decode(p,F):
    nxt=[0,p]; par={}; kids={}; roots=[]
    def visit(c,t,w):
        v=nxt[c]; nxt[c]+=1; par[v]=w
        kids[v]=[visit(1-c,y,v) for y in t]
        return v
    for c,m,t in F: roots.append(visit(c,t,10 if m else -1))
    return par,kids,roots

def budget(p,F,ell,unit):
    par,ch,roots=decode(p,F)
    def H(v): return set(ch[v])|({par[v]} if par[v]>=0 else set())
    def lb(v):
        if ch[v]: return 2+sum(lb(w)-1 for w in ch[v])
        if par[v]==-1: return 0
        # A private leaf has >=3 vertices on its own side. At size 3,
        # since ell<=2, its two companions must both have its own color.
        same=[u for u in range(10) if u!=v and (u<p)==(v<p)]
        for i,j in combinations(same,2):
            z=H(i)
            if z!=H(j) or len(z)>1: continue
            if 10 in z:
                if not unit: return 3   # attachment labels not fixed yet
            elif par[v] not in z: return 3
        return 4
    for v in roots:
        if par[v]==10:
            if lb(v)>10: return False
        elif sum(lb(w)-1 for w in ch[v])>5: return False
    return True

def reach(R,u,L):
    seen=fr=1<<u
    while fr:
        x=fr&-fr; fr-=x
        new=R[x.bit_length()-1]&L&~seen
        seen|=new; fr|=new
    return seen
def masks(n):
    return [sum(1<<i for i in s) for d in (0,1,2) for s in combinations(range(n),d)]
T=range(10,13); V=range(13); virt=[(u,v) for u in T for v in T if u!=v]
def certify(E,n):
    R=[0]*n; B=[0]*n; A=(1<<n)-1; ss=masks(n)
    for u,v in E:
        assert u!=v and not R[u]&(1<<v)
        R[u]|=1<<v; B[v]|=1<<u
    for s in ss:
        L=A^s; z=(L&-L).bit_length()-1
        assert reach(R,z,L)==reach(B,z,L)==L
    W={}
    for u,v in E:
        R[u]^=1<<v
        for s in ss:
            if s&((1<<u)|(1<<v))==0 and reach(R,u,A^s)&(1<<v)==0:
                W[u,v]=s; break
        R[u]^=1<<v
    return len(ss),Counter((x.bit_count(),y.bit_count()) for x,y in zip(R,B)),W

def solve(p,F,ell,fixed,limit=0,proof=False):
    q=10-p; par,ch,roots=decode(p,F); pool=IDPool()
    P=range(p); Q=range(p,10)
    mandatory={(max(u,v),min(u,v)) for u,v in par.items() if 0<=v<10}
    edges={}
    for u in V:
        for v in V:
            if u==v or (u in T and v in T): continue
            if u in Q and v in P and (u,v) not in mandatory: continue
            if u in T and v in P and par[v]!=10: continue
            if u in Q and v in T and par[u]!=10: continue
            edges[u,v]=pool.id()
    C=[[edges[e]] for e in sorted(mandatory)]
    def at(l,k):
        if k<0: C.append([])
        elif k<len(l): C.extend(CardEnc.atmost(lits=l,bound=k,vpool=pool).clauses)
    def atleast(l,k): at([-x for x in l],len(l)-k)
    def eq(l,k): at(l,k); atleast(l,k)
    def row(u): return [x for (i,j),x in edges.items() if i==u]
    def col(v): return [x for (i,j),x in edges.items() if j==v]
    for v in P: eq(row(v),3); (eq if fixed else atleast)(col(v),4)
    for v in Q: eq(col(v),3); (eq if fixed else atleast)(row(v),4)
    for v in T:
        (eq if fixed else atleast)(row(v),1); (eq if fixed else atleast)(col(v),1)
    for v in roots:
        if par[v]==10: eq([edges[(t,v) if v in P else (v,t)] for t in T],1)
    eq([edges[u,v] for u in P for v in Q],ell)
    # Symmetry: the destinations (entering the private vertices) at the
    # marked P roots are ordered if those terminal incidences are unit.
    if fixed:
        mr=[v for v in roots if par[v]==10 and v in P]
        for j,v in enumerate(mr): C.append([edges[10+j,v]])
    X={}; S={}
    for v in range(10):
        w=par[v]
        if w<0: continue
        X[v]=[pool.id() for i in range(10)]
        S[v]=[pool.id() for i in V]
        x=X[v]; s=S[v]; at(s,2); C.append([x[v]])
        for i in range(10): C.append([-x[i],-s[i]])
        if w<10: C.extend([[-x[w]],[-s[w]]])
        for (i,j),e in edges.items():
            if v in P: i,j=j,i
            if i>=10: continue
            if i==v and (j==w if w<10 else j>=10):
                if j>=10: C.append([-e,-s[j]])
                continue
            C.append([-x[i],-e,s[j]]+([x[j]] if j<10 else []))
    for v in range(10):
        for i,j in combinations(ch[v],2):
            for z in range(10): C.append([-X[i][z],-X[j][z]])
        if v in X:
            for i in ch[v]:
                for z in range(10): C.append([-X[i][z],X[v][z],S[v][z]])
    # Crossing clauses are added on demand, from exact reachability.
    all13=(1<<13)-1; ss=masks(13)
    with Solver(name='g4',bootstrap_with=C,with_proof=proof) as sol:
        lazy=0
        while True:
            if limit:
                sol.conf_budget(limit)
                ans=sol.solve_limited()
            else: ans=sol.solve()
            if ans is not True:
                pr=sol.get_proof() if proof and ans is False else []
                return ('UNSAT' if ans is False else 'UNKNOWN'),lazy,pr
            model=set(sol.get_model())
            E=[e for e,h in edges.items() if h in model]
            def cuttest(L,src,dst,virtual):
                R=[0]*13
                for u,v in E+(virt if virtual else []): R[u]|=1<<v
                Xmask=reach(R,src,L); Y=L&~Xmask
                if Y&dst:
                    sol.add_clause([h for (i,j),h in edges.items() if (Xmask>>i)&1 and (Y>>j)&1])
                    return 1
                return 0
            added=0
            for s in ss:
                L=all13^s; z=(L&-L).bit_length()-1
                added+=cuttest(L,z,L,True)
                if added: break
                for i in range(1,13):
                    if L>>i&1:
                        added+=cuttest(L,i,1<<z,True)
                        if added: break
                if added: break
            if not added:
                for s in ss:
                    if s&1023: continue
                    L=all13^s
                    for i in T:
                        if L>>i&1:
                            added+=cuttest(L,i,L&7168,False)
                            if added: break
                    if added: break
            if fixed and not added:
                for i in range(10):
                    added+=cuttest(1023,i,1023,False)
                    if added: break
            lazy+=added
            if added: continue
            n,d,W=certify(E+virt,13)
            assert all(e in W for e in E)
            def embed(i,j): return i+10*j if i<10 else i+30
            assembled=[(embed(u,j),embed(v,j)) for j in range(4) for u,v in E]
            m,d2,W2=certify(assembled,43)
            assert len(W2)==len(assembled) and (3,3) not in d2
            return 'CANDIDATE',lazy,(E,{e:W[e] for e in E},m,d2,sorted(W2.items()))

def cases(fixed):
    for p in ([5] if fixed else [3,4,5]):
        q=10-p
        for f in range(8-q):
            for ell in ([2-f] if fixed else range(8-q-f)):
                if fixed and ell==0: continue
                for a in range(8-q-f):
                    for b in range(8-p-f):
                        if p==q and a>b: continue
                        for F in forestgen(p,q,f,a,b):
                            if budget(p,F,ell,fixed):
                                par,ch,_=decode(p,F)
                                if not fixed or all(len(ch[v])+(par[v]>=0)<=4 for v in par):
                                    yield (p,f,ell,a,b),F
'''
(work/'engine.py').write_text(src)
print("engine",work,flush=True)
exec(compile(src,"engine.py","exec"))
from time import monotonic
begin=monotonic()
for fixed in (True,False):
    cs=list(cases(fixed)); print("case inventory",fixed,len(cs),sorted(Counter(k[:3] for k,F in cs).items()),flush=True)
    if not fixed: continue
    counts=Counter(); lazy=0; unknown=[]
    for j,(k,F) in enumerate(cs):
        if monotonic()-begin>220:
            print("stopped at",j,flush=True); break
        status,c,data=solve(k[0],F,k[2],True,limit=35000)
        counts[k,status]+=1; lazy+=c
        if status=='UNKNOWN': unknown.append(j)
        if status=='CANDIDATE':
            print(status,data,flush=True); break
    print("fixed statuses",sorted(counts.items()),"lazy",lazy,"unknown indices",unknown,"sec",round(monotonic()-begin,2),flush=True)
```
