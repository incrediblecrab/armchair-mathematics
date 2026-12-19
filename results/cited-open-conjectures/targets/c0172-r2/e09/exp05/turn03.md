```python
from pathlib import Path
src = r'''
from itertools import product, combinations
from collections import Counter, defaultdict
from pysat.solvers import Solver

def edge(u,v): return (u,v) if u<v else (v,u)
def sides(f): return [edge(v,f[(i+1)%len(f)]) for i,v in enumerate(f)]
def junction(shapes):
    # Arm 0 is the exterior in the disk; None leaves its pentagon unfilled.
    mids=(1,4,5); ends=(2,3,6)
    F=[ends]; groups=[]; caps=[]; n=7
    for i,K in enumerate(shapes):
        j=(i+1)%3
        a=(0,mids[i],ends[i],ends[j],mids[j])
        start=len(F)
        if K is None:
            F.append(a); caps.append(set())
        else:
            assert len(K)==5 and sum(K)==5 and all(0<=d<=4 for d in K)
            b=list(range(n,n+5)); h=n+5; n+=6; t=0
            for z,k in enumerate(K):
                for l in range(k):
                    F.append((a[z],b[(t+l)%5],b[(t+l+1)%5]))
                t+=k
                F.append((a[z],a[(z+1)%5],b[t%5]))
            caps.append(set(range(len(F),len(F)+5)))
            F.extend((h,b[z],b[(z+1)%5]) for z in range(5))
        groups.append(set(range(start,len(F))))
    inc=defaultdict(list); links=[defaultdict(set) for v in range(n)]
    for j,f in enumerate(F):
        assert len(set(f))==len(f)
        for i,(v,e) in enumerate(zip(f,sides(f))):
            inc[e].append(j)
            x,y=f[i-1],f[(i+1)%len(f)]
            links[v][x].add(y); links[v][y].add(x)
    dual=[{} for f in F]
    for e,ls in inc.items():
        i,j=ls; assert i!=j and j not in dual[i]
        dual[i][j]=dual[j][i]=e
    for L in links:
        assert all(len(s)==2 for s in L.values())
        seen=set(); stack=[min(L)]
        while stack:
            v=stack.pop()
            if v not in seen: seen.add(v); stack.extend(L[v]-seen)
        assert len(seen)==len(L)
    assert n-len(inc)+len(F)==2
    return n,F,groups,caps,dict(inc),dual

def arms(J,depth):
    n,F,groups,caps,inc,dual=J
    out=[]
    for group in groups:
        paths=[]
        def rec(j,visited,es):
            if es: paths.append((es,j))
            if len(es)<depth:
                for k,e in dual[j].items():
                    if k in group and k not in visited:
                        rec(k,visited|{k},es+(e,))
        rec(0,{0},())
        out.append(paths)
    return out

def opened(J,D):
    n,F,groups,caps,inc,dual=J; D=set(D)
    opened={0}; stack=[0]; outer=F[0]
    def split(f,e):
        i,=[i for i,x in enumerate(sides(f)) if x==e]
        return f[i+1:]+f[:i+1]
    while stack:
        j=stack.pop()
        for k,e in dual[j].items():
            if e in D and k not in opened:
                a=split(outer,e); b=split(F[k],e)
                if a[-1]!=b[0]: b=b[::-1]
                assert (a[-1],a[0])==(b[0],b[-1])
                outer=a+b[1:-1]
                opened.add(k); stack.append(k)
    assert len(opened)==len(D)+1
    fs=[f for j,f in enumerate(F) if j not in opened]
    assert all(len(f)==3 for f in fs)
    counts=Counter(e for f in fs+[outer] for e in sides(f))
    assert set(counts)==set(inc)-D and set(counts.values())=={2}
    ns=[[] for v in range(n)]
    for u,v in counts: ns[u].append(v); ns[v].append(u)
    assert n-len(counts)+len(fs)+1==2
    return ns,fs,outer

class Color:
    def __init__(self,ns,fs):
        self.ns=ns; self.fs=fs; n=len(ns)
        self.s=Solver(name="g4"); add=self.s.add_clause
        x=lambda v,c: 1+4*v+c
        self.q=[1+4*n+v for v in range(n)]
        self.r=[1+5*n+j for j in range(len(fs))]
        for v,N in enumerate(ns):
            add([x(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): add([-x(v,a),-x(v,b)])
            if N:
                for P in combinations(range(4),min(3,len(N))-1):
                    add([-self.q[v]]+[x(u,c) for u in N for c in range(4) if c not in P])
        for r,f in zip(self.r,fs):
            for u,v in combinations(f,2):
                for c in range(4): add([-r,-x(u,c),-x(v,c)])
        for v in range(min(n,3)):
            for c in range(1,4): add([-x(v,c)]+[x(u,c-1) for u in range(v)])
    def get(self,ass):
        if not self.s.solve(assumptions=ass): return None
        m=set(self.s.get_model())
        return tuple(next(c for c in range(4) if 1+4*v+c in m) for v in range(len(self.ns)))
    def eval(self,w):
        B=[i for i,N in enumerate(self.ns) if len({w[v] for v in N})<min(3,len(N))]
        T=[j for j,f in enumerate(self.fs) if len({w[v] for v in f})<3]
        return B,T

def cover(ns,fs):
    n=len(ns); C=Color(ns,fs); Q=C.q; R=C.r
    try:
        w=C.get(Q+R)
        if w is not None:
            assert C.eval(w)==([],[])
            return 1,None
        # u_i means untouched; h_j means face j avoids every untouched vertex.
        # A witness covers exactly those assignments with u_B=h_T=0.
        with Solver(name='g4') as A:
            u=list(range(1,n+1)); h=list(range(n+1,n+1+len(fs)))
            for f,t in zip(fs,h):
                for v in f: A.add_clause([-t,-u[v]])
                A.add_clause([t]+[u[v] for v in f])
            k=0
            while A.solve():
                m=set(A.get_model())
                q=[Q[v] for v in range(n) if u[v] in m]
                r=[R[j] for j in range(len(fs)) if h[j] in m]
                w=C.get(Q+r)
                if w is None: w=C.get(q+R)
                if w is None: w=C.get(q+r)
                if w is None:
                    marks=[f for t,f in zip(h,fs) if t in m]
                    final=[list(N) for N in ns]
                    for f in marks:
                        g=len(final); final.append(list(f))
                        for v in f: final[v].append(g)
                    direct=Color(final,[])
                    try: assert direct.get(direct.q) is None
                    finally: direct.s.delete()
                    return k,marks
                B,T=C.eval(w); block=[u[v] for v in B]+[h[j] for j in T]
                assert not any(t in m for t in block)
                A.add_clause(block); k+=1
            return k,None
    finally: C.s.delete()
'''
Path("coord_junction3.py").write_text(src)
exec(src)
K=(1,1,1,1,1)
J=junction((None,K,K))
ps=arms(J,6)
print("19-vertex disk: arm paths by length", [sorted(Counter(len(es) for es,j in p).items()) for p in ps],flush=True)
stats=Counter(); hist=Counter(); pairs=0; deepest=0; biggest=(0,None)
for aa in product(*ps):
    D=tuple(sorted(e for es,j in aa for e in es))
    ns,fs,outer=opened(J,D)
    k,fail=cover(ns,fs)
    if fail is not None:
        print("CANDIDATE",D,"outer",outer,"bounded triangles",fs,"guard",fail,flush=True)
        break
    hist[k]+=1; pairs+=1<<len(fs)
    capend=all(aa[i][1] in J[3][i] for i in (1,2))
    stats[min(map(len,ns)),len(set(outer))==len(outer),k==1]+=1
    deepest+=capend
    if k>biggest[0]: biggest=(k,D)
else:
    print("ALL PASS. Labeled cuts",sum(hist.values()),"cut-markings",pairs,
          "both inner arms ending in caps",deepest)
    print("min degree, simple outer boundary, universal witness:",sorted(stats.items()))
    print("cover sizes:",sorted(hist.items()),"largest example",biggest)
```
