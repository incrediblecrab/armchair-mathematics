```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import random, time
import numpy as np
from pysat.solvers import Minisat22

# Grow P6-free quotients one vertex at a time. Expand each quotient class
# to four disjoint pentagons. This forces the pruning property even for
# adjacent quotient classes: use a vertex in a different pentagon of the
# second class. For nonadjacent classes use a neighbor in the first class.
rng=random.Random(137)
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def extend(A,m):
    return tuple(z|(((m>>i)&1)<<len(A)) for i,z in enumerate(A))+(m,)

def paths(A,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        rest=allow&~(A[u]|(1<<u))
        for w in bits(A[u]&allow):
            visit(P+(w,),rest)
            if len(out)==cap: return
    for v in reversed(range(len(A))):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if len(out)==cap: break
    return out

@lru_cache(None)
def places(n):
    C=list(cwr(range(n),3))
    return C,tuple(np.asarray(C,dtype=int).T)

def base(A,closed):
    a=np.asarray([z|(int(closed)<<v) for v,z in enumerate(A)],dtype=np.uint64)
    return np.uint64((1<<len(A))-1)^(a[:,None,None]|a[None,:,None]|a[None,None,:])

def step(B,init,S):
    R=np.zeros_like(S)
    for r,z in enumerate(B):
        R |= ((S&np.uint64(z))!=0).astype(np.uint64)<<np.uint64(r)
    for ax in range(3):
        X=np.moveaxis(R,ax,0)
        R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                for z in B]),0,ax)
    return init&R

def evaluate(A):
    B=[a|1<<v for v,a in enumerate(A)]
    init=base(A,False)
    U=step(B,init,init)
    C,ix=places(len(A))
    wins=np.flatnonzero(U[ix]==0)
    return U,[C[i] for i in wins]

def audit(A):
    n=len(A); V=range(n); F=(1<<n)-1; B=[a|1<<i for i,a in enumerate(A)]
    assert all(not (a>>i&1) for i,a in enumerate(A))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in comb(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in comb(range(6),2))
    def flood(i,m):
        seen=1<<i
        while True:
            new=seen
            for v in bits(seen): new|=A[v]&m
            if new==seen: return seen
            seen=new
    assert flood(0,F)==F
    count=0
    for I in comb(V,6):
        m=sum(1<<i for i in I)
        if sorted((A[i]&m).bit_count() for i in I)==[1,1,2,2,2,2]:
            count+=(flood(I[0],m)==m)
    P=[sum(1<<j for j in range(6) if abs(i-j)==1) for i in range(6)]
    assert all(any(P[i]&s not in (0,s) for i in bits(63^s)) for s in range(64)
               if 2<=s.bit_count()<=5)
    assert count==0
    I=[sum(1<<j for j in range(20) if i//5==j//5 and (i-j)%5 in (1,4)) for i in range(20)]
    assert not paths(I,1)
    E=[sum(((1<<20)-1)<<(20*w) for w in bits(A[v]))|(I[i]<<(20*v))
       for v in V for i in range(20)]
    assert all(z&~(w|1<<j) for i,z in enumerate(E) for j,w in enumerate(E) if i!=j)
    print("audit: order",len(E),"P6 subsets",20**6*count,
          "ordered pruning pairs checked",len(E)*(len(E)-1),flush=True)
    U,wins=evaluate(A)
    assert not wins
    C,_=places(n)
    for c in C:
        live=F&~(A[c[0]]|A[c[1]]|A[c[2]])
        for i,j,k in product(*(bits(B[v]) for v in c)):
            cov=A[i]|A[j]|A[k]
            for r in list(bits(live)):
                if not B[r]&~cov: live ^= 1<<r
            if not live: break
        assert live and live==int(U[c])
    print("independent two-turn safe-class histogram",
          sorted(Counter(int(U[c]).bit_count() for c in C).items()),flush=True)
    # A quotient capture in the same class is a finite win in the
    # expansion: one cop stays, another walks into a neighboring class.
    init=S=base(A,True)
    while True:
        T=step(B,init,S)
        assert np.all((T&S)==T)
        if np.array_equal(T,S): break
        S=T
    H=Counter(int(S[c]).bit_count() for c in C)
    weight=lambda c: (1540,4200,8000)[len(set(c))-1]
    print("actual expanded infinite-evasion states",
          sum(weight(c)*20*int(S[c]).bit_count() for c in C),
          "quotient start histogram",sorted(H.items()),"all placements",0 not in H,flush=True)
    if 0 not in H: print("CERT lex quotient triples, robber-class masks",[int(S[c]) for c in C],flush=True)

class Local:
    def var(self): self.top+=1; return self.top
    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z): return
        self.s.add_clause(sorted(z-{-1},key=abs))
    def AND(self,L):
        k=tuple(sorted(set(L)-{1}))
        if -1 in k or any(-i in k for i in k): return -1
        if len(k)<2: return k[0] if k else 1
        if k not in self.g:
            v=self.var(); self.g[k]=v
            for x in k: self.add([-v,x])
            self.add([v,*(-x for x in k)])
        return self.g[k]
    def safe(self,D,r): return self.AND(-self.E[d][r] for d in D)
    def opening(self,C):
        if C not in self.W:
            W=self.W[C]={}
            for r in self.V:
                z=self.safe(C,r)
                if z!=-1:
                    W[r]=v=self.var(); self.add([-v,z])
            self.add(W.values())
        return self.W[C]
    def learn(self,C,r,B,A):
        choice=self.W[C][r]
        for Q in product(*(bits(B[c]) for c in C)):
            if B[r]&~(A[Q[0]]|A[Q[1]]|A[Q[2]]): continue
            D=tuple(sorted(set(Q)))
            move=tuple(sorted({self.B[c][d] for c,d in zip(C,Q)}-{1}))
            key=(C,r,D,move)
            if key in self.rules: continue
            self.rules.add(key)
            # If r remains chosen and this particular move remains legal,
            # some robber destination must be outside the open cover.
            self.add([-choice,*(-x for x in move),
                      *(self.AND([self.B[r][w],self.safe(D,w)]) for w in self.V)])
    def __init__(self,A):
        self.A=A; self.n=n=len(A); self.V=range(n+1); self.top=1
        self.s=Minisat22(); self.s.add_clause([1]); self.g={}; self.rules=set(); self.W={}
        X=self.X=[self.var() for i in range(n)]
        self.add(X)
        self.s.set_phases([z if rng.random()<.45 else -z for z in X])
        E=self.E=[[-1]*(n+1) for i in self.V]
        for i,j in comb(range(n),2):
            E[i][j]=E[j][i]=1 if A[i]>>j&1 else -1
        for i in range(n): E[n][i]=E[i][n]=X[i]
        self.B=[row.copy() for row in E]
        for v in self.V: self.B[v][v]=1
    def run(self,stop):
        # Block a winning placement even before choosing the first extension.
        # Old legal replies on old starts remain legal but may gain an escape
        # through the new vertex. Do not prohibit that escape.
        _,oldwins=evaluate(self.A)
        if oldwins:
            C=rng.choice(oldwins); self.opening(C)
            B=[z|1<<i for i,z in enumerate(self.A)]+[1<<self.n]
            old=self.A+(0,)
            for r in self.W[C]:
                if r<self.n and not (self.A[C[0]]|self.A[C[1]]|self.A[C[2]])>>r&1:
                    self.learn(C,r,B,old)
        while time.monotonic()<stop:
            self.s.conf_budget(300)
            ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: stats["exhausted neighborhoods"]+=1; return
            M=self.s.get_model(); stats["SAT visits"]+=1
            mask=sum(1<<i for i,x in enumerate(self.X) if M[x-1]>0)
            A=extend(self.A,mask); pp=paths(A,30)
            if pp:
                for P in pp:
                    at=P.index(self.n)
                    self.add((-1 if abs(at-j)==1 else 1)*self.X[w]
                             for j,w in enumerate(P) if j!=at)
                continue
            U,wins=evaluate(A); stats["P6-free visits"]+=1
            if not wins:
                print("ALL OPENINGS DEFEATED; quotient rows",A,flush=True)
                audit(A)
                raise Found
            remember(A,len(wins))
            B=[z|1<<v for v,z in enumerate(A)]
            for C,W in self.W.items():
                r=next(i for i,v in W.items() if M[v-1]>0)
                if not int(U[C])>>r&1:
                    before=len(self.rules); self.learn(C,r,B,A)
                    assert len(self.rules)>before
                    break
            else:
                C=rng.choice(wins)
                assert C not in self.W
                W=self.opening(C)
                for r in W:
                    if not (A[C[0]]|A[C[1]]|A[C[2]])>>r&1: self.learn(C,r,B,A)

class Found(Exception): pass
stats=Counter(); pool=defaultdict(dict); record=None
def remember(A,nwins):
    global record
    n=len(A); total=len(places(n)[0]); score=nwins/total
    if not record or score<record[0]:
        record=(score,nwins,total,A)
        print("new fewest winning placement profiles (fraction)",nwins,"/",total,
              "quotient order",n,"rows",A,flush=True)
    if n>=27: return
    bucket=pool[n]
    if A in bucket: return
    if len(bucket)<12 or nwins<max(bucket.values()):
        bucket[A]=nwins
        if len(bucket)>12: del bucket[max(bucket,key=bucket.get)]

seeds=[
(290,581,394,84,808,209,1066,36,1045,18,320),
(2338,1605,394,2132,1832,209,810,36,1109,82,274,9),
(34,901,1098,20,936,1105,2468,1106,4178,3090,4772,576,1280),
(34,1925,2122,20,1960,2129,4516,8786,9298,6290,6418,9764,1600,2432),
(34,389,586,20,424,593,31908,82,32274,292,6464,9536,17728,18752,12608),
(34,389,586,20,424,593,1188,63570,1554,63780,320,12928,19072,35456,37504,25216),
(34,261,714,20,296,721,64804,97572,98514,98340,6336,9408,17600,18624,12480,832,896)]
def delete(A,v):
    return tuple((z&((1<<v)-1))|((z>>(v+1))<<v) for i,z in enumerate(A) if i!=v)
def connected(A):
    seen=1
    while True:
        new=seen
        for v in bits(seen): new|=A[v]
        if new==seen: return new==(1<<len(A))-1
        seen=new

start=time.monotonic()
try:
    for A in seeds:
        assert not paths(A,1)
        remember(A,len(evaluate(A)[1]))
    while time.monotonic()-start<270:
        n=rng.choice(sorted(pool))
        vals=sorted(pool[n],key=pool[n].get)
        A=vals[min(rng.randrange(len(vals)),rng.randrange(len(vals)))]
        if rng.random()<.37 and n>9:
            D=delete(A,rng.randrange(6,n))
            if connected(D): A=D
        q=Local(A)
        try:
            stats["local searches"]+=1
            q.run(min(start+270,time.monotonic()+1.8))
        finally: q.s.delete()
except Found:
    stats["audited survivors"]+=1
print("exact model and bounded-neighborhood statistics",dict(stats),
      "best winning/total and quotient rows",record[1:],flush=True)
```
