```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

# Search rooted graphs with an explicitly fold-free substitution: replace each
# quotient vertex by four disjoint pentagons. Distinct adjacent quotient
# vertices give a complete join. This is a restriction on the search family.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def cyc(i,j): return (i-j)%6 in (1,5)

def paths(A,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        for w in bits(allow&A[u]):
            visit(P+(w,),allow&~(A[u]|(1<<u)))
            if len(out)==cap: return
    for v in range(len(A)):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if len(out)==cap: break
    return out

def flood(A,v,mask):
    reach=1<<v
    while True:
        t=reach
        for u in bits(reach): t|=A[u]&mask
        if t==reach: return t
        reach=t

def templates(k):
    out=set()
    for H in combinations(range(6),6-k):
        for P in permutations(H+tuple(range(6,6+k))):
            if P[0]>P[-1]: continue
            L=[]
            for i,j in combinations(range(6),2):
                u,v=sorted((P[i],P[j]))
                if v<6:
                    if cyc(u,v)!=(j==i+1): break
                else: L.append((u,v,-1 if j==i+1 else 1))
            else: out.add(tuple(sorted(L)))
    return sorted(out)

T={k:templates(k) for k in (1,2)}

def initial(A,closed):
    a=np.asarray([z|(int(closed)<<v) for v,z in enumerate(A)],dtype=np.uint64)
    return np.uint64((1<<len(A))-1)^(a[:,None,None]|a[None,:,None]|a[None,None,:])

def step(B,base,S):
    R=np.zeros_like(S)
    for r,v in enumerate(B):
        R |= ((S&np.uint64(v))!=0).astype(np.uint64)<<np.uint64(r)
    for ax in range(3):
        X=np.moveaxis(R,ax,0)
        R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                for z in B]),0,ax)
    return base&R

def two(A):
    # For any placement of three real cops and any quotient class r not
    # openly dominated, the robber can start in a pentagon unused by the cops.
    # No cop can enter that pentagon on move one. A reply must openly dominate
    # r to cover a pass, and openly dominate each neighbor t of r to cover
    # the whole t-class (three cops there cannot cover its four pentagons).
    # Conversely such a reply traps EVERY starting vertex of r.
    B=[a|1<<v for v,a in enumerate(A)]
    base=initial(A,False)
    return step(B,base,base)

def audit(A):
    from math import prod
    n=len(A); V=range(n); B=[a|1<<v for v,a in enumerate(A)]
    assert flood(A,0,(1<<n)-1)==(1<<n)-1
    assert all(bool(A[i]>>j&1)==cyc(i,j) for i,j in combinations(range(6),2))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in combinations(V,2))
    assert all(not (a>>i&1) for i,a in enumerate(A))
    qpaths=0
    for H in combinations(V,6):
        m=sum(1<<v for v in H)
        if sorted((A[v]&m).bit_count() for v in H)==[1,1,2,2,2,2]:
            qpaths+=flood(A,H[0],m)==m
    # Test every possible nontrivial proper module of P6. Intersecting a
    # substitution class with an induced subgraph always gives a module.
    P=[sum(1<<j for j in range(6) if abs(i-j)==1) for i in range(6)]
    mods=[m for m in range(1,63) if 1<m.bit_count()<6 and
          all((P[v]&m) in (0,m) for v in bits(63^m))]
    assert not mods
    internal=[sum(1<<j for j in range(20) if i//5==j//5 and (i-j)%5 in (1,4))
              for i in range(20)]
    assert not paths(internal,1)
    assert qpaths==0
    classes=[((1<<20)-1)<<(20*v) for v in V]
    E=[sum(classes[q] for q in bits(A[v]))|(internal[j]<<(20*v))
       for v in V for j in range(20)]
    F=(1<<len(E))-1
    assert flood(E,0,F)==F
    assert all(E[i]&~(a|1<<j) for i in range(len(E)) for j,a in enumerate(E) if i!=j)
    print("AUDIT quotient P6 subsets",qpaths,"P6 proper nontrivial modules",mods,
          "expanded order",len(E),"expanded P6 subsets",20**6*qpaths,
          "verified ordered pruning witnesses",len(E)*(len(E)-1),flush=True)

    # Independent check of every two-turn opening with explicit, ordered
    # quotient moves, no tensor reduction.
    places=list(combinations_with_replacement(V,3))
    U=two(A); hist=Counter()
    for C in places:
        safe=((1<<n)-1)&~(A[C[0]]|A[C[1]]|A[C[2]])
        for D in product(*(bits(B[c]) for c in C)):
            covered=A[D[0]]|A[D[1]]|A[D[2]]
            for r in list(bits(safe)):
                if not B[r]&~covered: safe^=1<<r
            if not safe: break
        assert safe==int(U[C]) and safe
        hist[safe.bit_count()]+=1
    print("independent two-turn safe-class histogram",sorted(hist.items()),flush=True)

    # Exact unbounded evasion on the expansion: no immortal state can have
    # a cop in the robber's own class. That cop stays, so exiting loses;
    # a second cop walks to an adjacent class to cover the entire class.
    # Adjacency of distinct classes gives immediate capture. On the remaining
    # states every quotient move lifts, including passes, in both directions.
    # Thus the real fixed point is exactly the full preimage of this one.
    base=initial(A,True); S=base
    while True:
        hist=Counter(int(S[c]).bit_count() for c in places)
        print("FP safe quotient classes per placement",sorted(hist.items()),flush=True)
        M=step(B,base,S)
        assert np.all((M&S)==M)
        if np.array_equal(M,S): break
        S=M
    weight=lambda C: 20**3 if len(set(C))==3 else (1540 if len(set(C))==1 else 210*20)
    fullstates=sum(weight(C)*20*int(S[C]).bit_count() for C in places)
    print("EXACT expanded fixed-point states (unordered cop multisets)",fullstates,
          "every placement has a start",0 not in hist,flush=True)
    if 0 not in hist:
        print("fixed-point certificate: masks by lex quotient cop multiset",
              [int(S[c]) for c in places],flush=True)

class Search:
    def var(self): self.top+=1; return self.top
    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z): return
        self.s.add_clause(sorted(z-{-1},key=abs))
    def gate(self,L):
        k=tuple(sorted(set(L)-{1}))
        if -1 in k or any(-i in k for i in k): return -1
        if len(k)<2: return k[0] if k else 1
        if k not in self.g:
            v=self.var(); self.g[k]=v
            for x in k: self.s.add_clause([-v,x])
        return self.g[k]
    def safe(self,D,r): return self.gate(-self.E[d][r] for d in D)
    def esc(self,D,r):
        key=(D,r)
        if key not in self.e:
            L=[self.gate((self.B[r][w],self.safe(D,w))) for w in self.V]
            e=self.var(); self.e[key]=e; self.add([-e]+L)
        return self.e[key]
    def rule(self,C,r,Q):
        D=tuple(sorted(set(Q)))
        if set(D)<=set(C): return
        move=tuple(sorted({self.B[c][q] for c,q in zip(C,Q)}-{1}))
        if -1 in move: return
        key=(C,r,D,move)
        if key not in self.rules:
            self.rules.add(key)
            self.add([-self.W[C][r]]+[-x for x in move]+[self.esc(D,r)])
    def opening(self,C):
        if C not in self.W:
            W=self.W[C]={}
            for r in self.V:
                a=self.safe(C,r)
                if a!=-1:
                    W[r]=v=self.var(); self.add([-v,a])
            self.add(W.values())
    def learn(self,C,r,B,A):
        for Q in product(*(bits(B[c]) for c in C)):
            if not B[r]&~(A[Q[0]]|A[Q[1]]|A[Q[2]]): self.rule(C,r,Q)
    def __init__(self,n):
        self.s=Cadical195(); self.s.add_clause([1]); self.top=1
        self.V=range(n); self.cs=list(combinations_with_replacement(self.V,3)); self.F=(1<<n)-1
        self.g={}; self.e={}; self.rules=set(); self.W={}; self.st=Counter(); self.free=set()
        C=(0,1,3)
        # On the root, class 3 is the only one not openly dominated by C;
        # staying at 3 and moving 1->2 dominates its closed neighborhood
        # on ANY extension, since a cop at 3 covers all its external neighbors.
        E=self.E=[[-1]*n for _ in self.V]
        for i,j in combinations(self.V,2):
            E[i][j]=E[j][i]=((1 if cyc(i,j) else -1) if j<6 else
                              -1 if j==6 and i in C else self.var())
        self.B=[r.copy() for r in E]
        for v in self.V: self.B[v][v]=1
        self.W[C]={6:1}
        for k in (1,2):
            for X in combinations(range(6,n),k):
                q=tuple(range(6))+X
                for t in T[k]: self.add(s*E[q[i]][q[j]] for i,j,s in t)
        for i,j in combinations(range(7,n),2):
            pref=1; cols=[v for v in self.V if v not in (i,j)]
            for h in cols:
                a,b=E[i][h],E[j][h]; self.add([-pref,a,-b])
                if h!=cols[-1]:
                    p=self.var(); self.add([-pref,-a,-b,p]); self.add([-pref,a,b,p]); pref=p
        for D in combinations(self.V,3): self.add(self.safe(D,r) for r in self.V)
        for Q in product(*[[q for q in self.V if self.B[c][q]!=-1] for c in C]):
            self.rule(C,6,Q)
    def run(self,secs):
        stop=time.monotonic()+secs; best=-1
        while time.monotonic()<stop:
            self.s.conf_budget(600); ans=self.s.solve_limited()
            if ans is None:
                self.st["budget_chunks"]+=1; continue
            if not ans: return "UNSAT",best
            M=self.s.get_model(); self.st["visits"]+=1
            A=tuple(sum(1<<j for j,z in enumerate(row) if z==1 or (z>1 and M[z-1]>0))
                    for row in self.E)
            conn=flood(A,0,self.F)
            if conn!=self.F:
                self.add(self.E[i][j] for i in bits(conn) for j in bits(self.F^conn))
                self.st["cuts"]+=1; continue
            pp=paths(A,60)
            if pp:
                for P in pp:
                    self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in combinations(range(6),2))
                self.st["P6 clauses"]+=len(pp); continue
            self.free.add(A); self.st["free visits"]+=1
            B=[z|1<<v for v,z in enumerate(A)]; U=two(A)
            wins=[c for c in self.cs if not U[c]]
            best=max(best,len(self.cs)-len(wins))
            if not wins:
                print("FIRST SURVIVOR: quotient adjacency rows",A,flush=True)
                audit(A)
                return "survivor",best
            changed=False
            for C,W in list(self.W.items()):
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if not int(U[C])>>r&1:
                    k=len(self.rules); self.learn(C,r,B,A); assert len(self.rules)>k; changed=True
            new=[c for c in wins if c not in self.W]
            if new:
                C=min(new,key=lambda c:((self.F&~(A[c[0]]|A[c[1]]|A[c[2]])).bit_count(),c))
                self.opening(C)
                for r in bits(self.F&~(A[C[0]]|A[C[1]]|A[C[2]])): self.learn(C,r,B,A)
            else: assert changed
        return "bounded",best

start=time.monotonic()
seeds=[
    (290,581,394,84,808,209,1066,36,1045,18,320),
    (2338,1605,394,2132,1832,209,810,36,1109,82,274,9),
    (34,901,1098,20,936,1105,2468,1106,4178,3090,4772,576,1280),
    (34,1925,2122,20,1960,2129,4516,8786,9298,6290,6418,9764,1600,2432),
    (34,389,586,20,424,593,31908,82,32274,292,6464,9536,17728,18752,12608),
    (34,389,586,20,424,593,1188,63570,1554,63780,320,12928,19072,35456,37504,25216),
    (34,261,714,20,296,721,64804,97572,98514,98340,6336,9408,17600,18624,12480,832,896),
    (34,773,64778,1300,7976,64529,223232,33280,63518,31890,8764,983924,17204,1001316,996196,420,288832,550976,616448,419840)]
for A in seeds:
    U=two(A); win=sum(not U[c] for c in combinations_with_replacement(range(len(A)),3))
    print("seed quotient order",len(A),"winning placement profiles",win,flush=True)
    if not win:
        print("FIRST SURVIVOR: quotient adjacency rows",A,flush=True)
        audit(A); break
else:
    for n,sec in [(7,2),(8,3),(9,6),(10,9),(11,18),(12,32),(13,42),(14,50),(16,52),(19,50)]:
        q=Search(n)
        try:
            cap=min(sec,278-(time.monotonic()-start))
            if cap<=0: break
            status,best=q.run(cap)
            print("quotient",n,status,dict(q.st),"distinct free",len(q.free),
                  "openings/rules",len(q.W),len(q.rules),"best surviving / total",best,len(q.cs),
                  flush=True)
            if status=="survivor": break
        finally: q.s.delete()
```
