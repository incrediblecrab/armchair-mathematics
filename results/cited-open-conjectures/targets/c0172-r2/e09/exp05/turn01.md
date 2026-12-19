```python
from pathlib import Path
src = r'''
from itertools import product, combinations, permutations
from collections import defaultdict, Counter
from functools import cached_property
from pysat.solvers import Solver

def key(xs): return tuple(sorted(xs))
def sides(f): return [key((u,v)) for u,v in zip(f,f[1:]+f[:1])]

class Surface:
    def __init__(self, faces):
        self.faces = tuple(tuple(f) for f in faces)
        self.n = 1+max(max(f) for f in faces)
        inc = defaultdict(list)
        for i,f in enumerate(self.faces):
            assert len(set(f)) == len(f) >= 3
            for e in sides(f): inc[e].append(i)
        assert all(len(js)==2 for js in inc.values())
        assert self.n-len(inc)+len(faces)==2
        self.inc=dict(inc)
        self.dual=[{} for _ in faces]
        for e,(i,j) in inc.items():
            self.dual[i][j]=self.dual[j][i]=e
        # Construct and verify the spherical rotation system from facial links.
        links=[defaultdict(set) for _ in range(self.n)]
        for f in self.faces:
            for i,v in enumerate(f):
                a,b=f[i-1],f[(i+1)%len(f)]
                links[v][a].add(b); links[v][b].add(a)
        rot=[]
        for link in links:
            assert all(len(s)==2 for s in link.values())
            a=min(link); seq=[a,min(link[a])]
            while True:
                b,=(link[seq[-1]]-{seq[-2]})
                if b==a: break
                assert b not in seq
                seq.append(b)
            assert len(seq)==len(link)
            rot.append(seq)
        # Consistently orient the local cycles using their incident faces.
        visited={0}; stack=[0]
        while stack:
            v=stack.pop(); r=rot[v]
            for i,w in enumerate(r):
                u=r[(i+1)%len(r)]
                f,=[self.faces[j] for j in inc[key((v,w))]
                    if u in (self.faces[j][(self.faces[j].index(v)-1)%len(self.faces[j])],
                             self.faces[j][(self.faces[j].index(v)+1)%len(self.faces[j])])]
                k=f.index(w)
                z=next(t for t in (f[k-1],f[(k+1)%len(f)]) if t!=v)
                s=rot[w]; k=s.index(v)
                if s[k-1]!=z:
                    assert w not in visited
                    s.reverse()
                if w not in visited: visited.add(w); stack.append(w)
        assert len(visited)==self.n
        self.rot=rot
    def open(self, cuts, root=0):
        cuts=frozenset(cuts)
        ro=[[w for w in ns if key((v,w)) not in cuts] for v,ns in enumerate(self.rot)]
        assert all(ro)
        opened={root}; stack=[root]
        while stack:
            for j,e in self.dual[stack.pop()].items():
                if e in cuts and j not in opened: opened.add(j); stack.append(j)
        assert len(opened)==len(cuts)+1
        keep=[i for i in range(len(self.faces)) if i not in opened]
        assert all(len(self.faces[i])==3 for i in keep)
        unused={(v,w) for v,s in enumerate(ro) for w in s}
        walks=[]
        while unused:
            start=min(unused); v,w=start; walk=[]
            while True:
                unused.remove((v,w)); walk.append(v)
                s=ro[w]; v,w=w,s[(s.index(v)+1)%len(s)]
                if (v,w)==start: break
            walks.append(key(walk))
        h=Counter(walks)
        for i in keep:
            f=key(self.faces[i]); assert h[f]>0; h[f]-=1
        outer,=h.elements()
        assert len(outer)==sum(len(self.faces[i]) for i in opened)-2*len(cuts)
        assert self.n-sum(map(len,ro))//2+len(walks)==2
        return ro,keep,outer

def octa():
    basis=(0,1,2); F=[basis]; groups=[]
    for bits in product(range(2),repeat=3):
        if sum(bits)>=2: F.append(tuple(i+3*b for i,b in enumerate(bits)))
    for i in basis:
        old=tuple(j+3*(j==i) for j in basis); ids=set()
        for bits in product(range(2),repeat=3):
            if any(bits):
                ids.add(len(F))
                F.append(tuple(6+3*i+j if b else old[j] for j,b in enumerate(bits)))
        groups.append(ids)
    return Surface(F),groups

def paths(s, group, depth):
    ans=[]
    def visit(i,seen,es):
        if es: ans.append(tuple(es))
        if len(es)<depth:
            for j,e in s.dual[i].items():
                if j in group and j not in seen:
                    visit(j,seen|{j},es+[e])
    visit(0,{0},[])
    return ans

def octcuts():
    s,g=octa()
    ps=[paths(s,G,4) for G in g]
    cuts={key(a+b+c) for a,b,c in product(*ps)}
    orbits={}
    for cut in sorted(cuts):
        if cut in orbits: continue
        def image(p):
            im=list(p)+[3+j for j in p]+[6+3*p[i]+p[j] for i in range(3) for j in range(3)]
            return key(key((im[u],im[v])) for u,v in cut)
        orbit={image(p) for p in permutations(range(3))}
        assert orbit<=cuts
        for c in orbit: orbits[c]=cut
    return s,ps,Counter(orbits.values())

class Oracle:
    def __init__(self,ro,faces):
        self.ro=ro; self.faces=faces
        self.n=n=len(ro); self.m=m=len(faces)
        self.s=Solver(name="g4")
        add=self.s.add_clause
        self.x=lambda i,c: 1+4*i+c
        x=self.x
        self.q=[4*n+1+i for i in range(n)]
        self.r=[5*n+1+j for j in range(m)]
        for i in range(n):
            add([x(i,c) for c in range(4)])
            for a,b in combinations(range(4),2): add([-x(i,a),-x(i,b)])
            t=min(len(ro[i]),3)
            if t:
                for S in combinations(range(4),t-1):
                    add([-self.q[i]]+[x(w,c) for w in ro[i] for c in range(4) if c not in S])
        for r,f in zip(self.r,faces):
            for u,v in combinations(f,2):
                for c in range(4): add([-r,-x(u,c),-x(v,c)])
        # Only color-name symmetry; never assume that adjacent colors differ.
        for i in range(min(n,3)):
            for c in range(1,4):
                add([-x(i,c)]+[x(j,c-1) for j in range(i)])
    def solve(self,ass):
        if not self.s.solve(assumptions=ass): return None
        mod=set(self.s.get_model())
        return tuple(next(c for c in range(4) if self.x(i,c) in mod) for i in range(self.n))
    def eval(self,w):
        B={i for i,ns in enumerate(self.ro) if len({w[v] for v in ns})<min(3,len(ns))}
        R={j for j,f in enumerate(self.faces) if len({w[v] for v in f})==3}
        return B,R
    def close(self): self.s.delete()
'''
Path("ycuts.py").write_text(src)
from ycuts import *
s,ps,reps=octcuts()
print("arm counts by length:",[sorted(Counter(map(len,p)).items()) for p in ps])
print("labeled cuts, symmetry representatives:",sum(reps.values()),len(reps))
stats=Counter(); hard=[]
for cut,weight in sorted(reps.items()):
    ro,idx,outer=s.open(cut)
    O=Oracle(ro,[s.faces[j] for j in idx])
    w=O.solve(O.q+O.r)
    if w is not None:
        assert O.eval(w)==(set(),set(range(len(idx))))
    else:
        hard.append(cut)
        a=O.solve(O.q); b=O.solve(O.r)
        assert a is not None and not O.eval(a)[0]
        assert b is not None and len(O.eval(b)[1])==len(idx)
    stats[min(map(len,ro)),len(set(outer))==len(outer),w is not None]+=weight
    O.close()
print("labeled counts (minimum degree, simple outer boundary, one witness covers every marking):")
print(sorted(stats.items()))
print("representatives requiring marking-dependent search:",len(hard))
import json
Path("yhard.json").write_text(json.dumps(hard))
```
