```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def comp(A,s):
    while s:
        f = c = s & -s
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & s & ~c
            c |= f
        yield c
        s ^= c

class Game:
    def __init__(self,F,U):
        self.F,self.U = F,U
        self.n = n = len(F)
        self.full = (1<<n)-1
        self.f = [a|1<<i for i,a in enumerate(F)]
        self.nb = [list(bits(a)) for a in self.f]
        w = max(map(len,self.nb))
        self.ix = np.array([a+[a[0]]*(w-len(a)) for a in self.nb])
        self.tabs = []
        for off in range(0,n,8):
            b = [0]*256
            for m in range(1,256):
                j = off+(m&-m).bit_length()-1
                b[m] = b[m&(m-1)]|((U[j]|1<<j) if j<n else 0)
            self.tabs.append(np.array(b,dtype=np.uint32))
        self.cache = {}

    def expand(self,T):
        return self.tabs[0][T&255]|self.tabs[1][(T>>8)&255]|self.tabs[2][T>>16]

    def trap(self,s,h):
        T = np.full((self.n,)*h,s,dtype=np.uint32)
        safe = np.array([self.full^a for a in self.f],dtype=np.uint32)
        for ax in range(h):
            shape = [1]*h
            shape[ax] = self.n
            T &= safe.reshape(shape)
        while T.any():
            E = self.expand(T)
            for ax in range(h):
                E = np.bitwise_and.reduce(np.take(E,self.ix,axis=ax),axis=ax+1)
            new = T&E
            if np.array_equal(new,T):
                break
            T = new
        return T

    def park(self,K):
        L = []
        for s in K:
            a = 0
            for c in comp(self.U,s):
                if c not in self.cache:
                    T = self.trap(c,2)
                    assert not T.any() or T.all()
                    self.cache[c] = bool(T.any())
                if self.cache[c]:
                    a |= c
            L.append(a)
        return L

    def guards(self):
        K = self.park([self.full^a for a in self.f])
        history = [tuple(K)]
        while any(K):
            P = list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            S = K.copy()
            for v,ne in enumerate(self.nb):
                for w in ne:
                    S[v] &= P[w]
            L = self.park(S)
            if L==K:
                break
            history.extend((tuple(S),tuple(L)))
            K = L
        return history

def paths(A):
    h = [0]*6
    def dfs(i,d,av):
        h[d] += 1
        if d<5:
            for j in bits(A[i]&av):
                dfs(j,d+1,av&~A[i])
    for i in range(len(A)):
        dfs(i,0,((1<<len(A))-1)^(1<<i))
    return (h[0],*(v//2 for v in h[1:]))

P = list(combinations(range(5),2))
Pmask = [sum(1<<j for j,t in enumerate(P) if set(t).isdisjoint(s)) for s in P]
B = 1|Pmask[0]

def interval(zmode,rectangle):
    F = [0]*23
    for g,off in ((20,0),(21,10)):
        for i in range(10):
            F[off+i] = Pmask[i]<<off
        for i in bits(B):
            edge(F,g,off+i)
    edge(F,20,21)
    if zmode in ("leaf","triangle"):
        edge(F,20,22)
        if zmode=="triangle":
            edge(F,21,22)
    else:
        for i in bits(F[0]):
            edge(F,i,22)
    U = F.copy()
    for g,off in ((20,0),(21,10)):
        for i in range(10):
            edge(U,g,off+i)
    if rectangle:
        for i in bits(B):
            for j in bits(B):
                edge(U,i,10+j)
    return F,U

def path_clauses(F,U,opt):
    n = len(F)
    idx = {p:e for e,p in enumerate(opt,1)}
    clauses = set()
    def dfs(path,av,lits):
        i = path[-1]
        if len(path)==6:
            if path[0]<i:
                clauses.add(tuple(sorted(lits)))
            return
        for j in bits(U[i]&av):
            new = lits.copy()
            v = idx.get(tuple(sorted((i,j))))
            if v is not None:
                new.append(-v)
            for k in path[:-1]:
                v = idx.get(tuple(sorted((k,j))))
                if v is not None:
                    new.append(v)
            dfs(path+(j,),av&~F[i]&~(1<<j),new)
    for i in range(n):
        dfs((i,),((1<<n)-1)^(1<<i),[])
    return clauses

def hull_supports(F,U,opt,clauses,cap):
    top = len(opt)
    cnf = list(clauses)
    for i in range(23):
        xs = [e for e,p in enumerate(opt,1) if i in p]
        slack = cap-F[i].bit_count()
        if slack<0:
            return None
        if slack<len(xs):
            enc = CardEnc.atmost(xs,slack,top_id=top,encoding=EncType.seqcounter)
            top = max(top,enc.nv)
            cnf.extend(enc.clauses)
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        if not solver.solve():
            return None
        seen = set()
        supports = []
        def read():
            positive = {e for e in solver.get_model() if 1<=e<=len(opt)}
            seen.update(e if e in positive else -e for e in range(1,len(opt)+1))
            s = sum(1<<(e-1) for e in positive)
            supports.append(s)
            A = F.copy()
            for j in bits(s):
                edge(A,*opt[j])
            assert max(a.bit_count() for a in A)<=cap and paths(A)[-1]==0
        read()
        for e in range(1,len(opt)+1):
            for lit in (-e,e):
                if lit not in seen and solver.solve(assumptions=[lit]):
                    read()
    L,V = F.copy(),F.copy()
    for e,p in enumerate(opt,1):
        if e in seen:
            edge(V,*p)
            if -e not in seen:
                edge(L,*p)
    return L,V,supports

strict = []
for zmode in ("triangle","leaf","twin"):
    for rectangle in (False,True):
        F,U = interval(zmode,rectangle)
        opt = [(i,j) for i in range(23) for j in bits(U[i]&~F[i]) if j>i]
        clauses = path_clauses(F,U,opt)
        print("template",zmode,rectangle,"optional/forbidden path clauses",len(opt),len(clauses),flush=True)
        for cap in (9,10,11,12):
            result = hull_supports(F,U,opt,clauses,cap)
            if result is None:
                print(" cap",cap,"no P6-free support")
                continue
            L,V,support = result
            H = Game(L,V).guards()
            kind = "stationary" if not all(H[0]) else "strict switch" if not all(H[-1]) else "open"
            print(" cap",cap,kind,"supported optional bits",sum((a^b).bit_count() for a,b in zip(L,V))//2,
                  "trace",[(sum(x.bit_count() for x in k),sum(map(bool,k))) for k in H],flush=True)
            if kind=="strict switch":
                strict.append((cap,zmode,rectangle,L,V,opt,support))
            if kind=="open":
                g = Game(L,V)
                T = g.trap(g.full,3)
                qs = list(combinations_with_replacement(range(23),3))
                print("  unrestricted RELAXED placement coverage",sum(bool(T[p]) for p in qs),len(qs))
                if L==V and all(T[p] for p in qs):
                    print("candidate",L,paths(L),"lexicographic triple masks",[int(T[p]) for p in qs])
if strict:
    cap,zmode,rectangle,L,V,opt,support = min(strict,key=lambda x:(x[0],-len(x[6])))
    print("best P6- and degree-supported strict interval",cap,zmode,rectangle,
          "forced",L,"possible",V,"support bit order",opt,
          "supporting completion masks over original F",support,flush=True)
```
