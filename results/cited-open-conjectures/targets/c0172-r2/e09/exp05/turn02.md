```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pysat.solvers import Solver

def key(x): return tuple(sorted(x))
def sides(f): return [key((v,f[(i+1)%len(f)])) for i,v in enumerate(f)]

class Surface:
    def __init__(self,F):
        self.F=tuple(map(tuple,F)); self.n=n=1+max(map(max,F))
        inc=defaultdict(list); links=[defaultdict(set) for _ in range(n)]
        for j,f in enumerate(F):
            assert len(set(f))==len(f)>=3
            for i,(v,e) in enumerate(zip(f,sides(f))):
                inc[e].append(j)
                a,b=f[i-1],f[(i+1)%len(f)]
                links[v][a].add(b); links[v][b].add(a)
        self.inc=dict(inc); self.dual=[{} for _ in F]
        for e,js in inc.items():
            a,b=js; assert a!=b and b not in self.dual[a]
            self.dual[a][b]=self.dual[b][a]=e
        for L in links:
            assert L and all(len(ns)==2 for ns in L.values())
            seen=set(); stack=[min(L)]
            while stack:
                v=stack.pop()
                if v not in seen: seen.add(v); stack.extend(L[v]-seen)
            assert seen==set(L)
        seen=set(); stack=[0]
        while stack:
            j=stack.pop()
            if j not in seen: seen.add(j); stack.extend(set(self.dual[j])-seen)
        assert len(seen)==len(F) and n-len(inc)+len(F)==2
    def open(self,cut):
        cut=set(cut); opened={0}; stack=[0]; outer=self.F[0]
        def split(w,e):
            i,=[i for i,x in enumerate(sides(w)) if x==e]
            return w[i+1:]+w[:i+1]
        while stack:
            j=stack.pop()
            for k,e in self.dual[j].items():
                if e in cut and k not in opened:
                    a=split(outer,e); b=split(self.F[k],e)
                    if a[-1]!=b[0]: b=b[::-1]
                    assert a[-1]==b[0] and a[0]==b[-1]
                    outer=a+b[1:-1]
                    opened.add(k); stack.append(k)
        assert len(opened)==len(cut)+1
        faces=[f for j,f in enumerate(self.F) if j not in opened]
        assert all(len(f)==3 for f in faces)
        counts=Counter(e for f in faces+[outer] for e in sides(f))
        assert set(counts)==set(self.inc)-cut and set(counts.values())=={2}
        ro=[[] for _ in range(self.n)]
        for u,v in counts: ro[u].append(v); ro[v].append(u)
        assert self.n-len(counts)+len(faces)+1==2
        return ro,faces,outer

def paths(s,group,limit):
    ans=[]
    def visit(i,seen,es):
        if es: ans.append(es)
        if len(es)<limit:
            for j,e in s.dual[i].items():
                if j in group and j not in seen: visit(j,seen|{j},es+(e,))
    visit(0,{0},())
    return ans

def octcuts():
    F=[(0,1,2)]; groups=[]
    for b in product(range(2),repeat=3):
        if sum(b)>=2: F.append(tuple(j+3*b[j] for j in range(3)))
    for i in range(3):
        old=tuple(j+3*(j==i) for j in range(3)); g=set()
        for b in product(range(2),repeat=3):
            if any(b):
                g.add(len(F)); F.append(tuple(6+3*i+j if b[j] else old[j] for j in range(3)))
        groups.append(g)
    s=Surface(F); ps=[paths(s,g,4) for g in groups]
    cuts={key(a+b+c) for a,b,c in product(*ps)}
    left=set(cuts); reps={}
    for D in sorted(cuts):
        if D not in left: continue
        orb=set()
        for p in permutations(range(3)):
            im=list(p)+[3+j for j in p]+[6+3*p[i]+p[j] for i in range(3) for j in range(3)]
            orb.add(key(key((im[u],im[v])) for u,v in D))
        assert orb<=left
        left-=orb; reps[D]=len(orb)
    assert not left
    return s,ps,reps

class Oracle:
    def __init__(self,ro,faces):
        self.ro=ro; self.faces=faces
        n=len(ro); self.s=Solver(name="g4"); add=self.s.add_clause
        x=lambda i,c: 1+4*i+c
        self.q=[4*n+1+i for i in range(n)]
        self.r=[5*n+1+j for j in range(len(faces))]
        for i,ns in enumerate(ro):
            add([x(i,c) for c in range(4)])
            for a,b in combinations(range(4),2): add([-x(i,a),-x(i,b)])
            if ns:
                for S in combinations(range(4),min(len(ns),3)-1):
                    add([-self.q[i]]+[x(w,c) for w in ns for c in range(4) if c not in S])
        for r,f in zip(self.r,faces):
            for u,v in combinations(f,2):
                for c in range(4): add([-r,-x(u,c),-x(v,c)])
        for i in range(min(n,3)):
            for c in range(1,4): add([-x(i,c)]+[x(j,c-1) for j in range(i)])
    def solve(self,ass):
        if not self.s.solve(assumptions=ass): return None
        mod=set(self.s.get_model())
        return tuple(next(c for c in range(4) if 1+4*i+c in mod) for i in range(len(self.ro)))
    def eval(self,w):
        B=[i for i,ns in enumerate(self.ro) if len({w[v] for v in ns})<min(3,len(ns))]
        T=[j for j,f in enumerate(self.faces) if len({w[v] for v in f})<3]
        return B,T

@lru_cache(None)
def umat(n):
    full=(1<<(1<<n))-1
    H=[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    return full,H

def cover(ro,faces):
    # U = vertices that a marking leaves untouched. The maximal allowable
    # marking for U consists of *all* bounded faces disjoint from U.
    O=Oracle(ro,faces)
    try:
        w=O.solve(O.q+O.r)
        if w is not None:
            assert O.eval(w)==([],[])
            return 1,None
        n=len(ro); full,H=umat(n); left=full
        fm=[sum(1<<v for v in f) for f in faces]
        fh=[H[a]|H[b]|H[c] for a,b,c in faces]
        count=0
        while left:
            U=(left&-left).bit_length()-1
            q=[x for i,x in enumerate(O.q) if U>>i&1]
            r=[x for j,x in enumerate(O.r) if not U&fm[j]]
            w=O.solve(O.q+r)
            if w is None: w=O.solve(q+O.r)
            if w is None: w=O.solve(q+r)
            if w is None: return count,(U,[f for j,f in enumerate(faces) if not U&fm[j]])
            B,T=O.eval(w)
            assert all(not(U>>i&1) for i in B) and all(U&fm[j] for j in T)
            accept=full
            for i in B: accept &= ~H[i]
            for j in T: accept &= fh[j]
            assert accept>>U&1
            left &= ~accept
            count+=1
        return count,None
    finally: O.s.delete()
'''
Path("coordinated_core.py").write_text(src)
exec(src)
s,ps,reps=octcuts()
print("arm counts", [sorted(Counter(map(len,p)).items()) for p in ps],
      "labeled cuts",sum(reps.values()),"representatives",len(reps),flush=True)
stats=Counter(); hist=Counter(); pairs=0; hardest=(0,None)
for D,mult in reps.items():
    ro,F,out=s.open(D); k,fail=cover(ro,F)
    if fail is not None:
        print("CANDIDATE",D,"outer",out,"surviving faces",F,"U and marks",fail,flush=True)
        break
    stats[min(map(len,ro)),len(set(out))==len(out),k==1]+=mult
    hist[k]+=1; pairs+=mult*(1<<len(F))
    if k>hardest[0]: hardest=(k,D)
else:
    print("ALL PASS. Labeled cut-marking pairs:",pairs)
    print("labeled (min degree, simple outer boundary, universal coloring):",sorted(stats.items()))
    print("representatives by cover size:",sorted(hist.items()),"largest cover example:",hardest)
```
