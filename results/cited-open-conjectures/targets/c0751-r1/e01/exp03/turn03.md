```python
from collections import defaultdict, Counter
from itertools import combinations, product
from math import gcd
from time import monotonic
from pysat.solvers import Solver

S14=[(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
     (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16=S14+[(-3,-3),(3,3)]
S18=S16+[(-3,3),(3,-3)]
A1=([(3*i-1,-1) for i in range(-1,3)]
    +[(2*i-1,0) for i in range(-5,7) if i!=1]
    +[(3*i+1,1) for i in range(-2,2)]+[(-1,2)])

def prim(v):
    g=gcd(*v)
    if not g: return None
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)

def cross(v,w):
    a,b,c=v; x,y,z=w
    return (b*z-c*y,c*x-a*z,a*y-b*x)

class Encoder:
    def __init__(self,n,solver):
        self.n=n; self.s=solver; self.gates={}; self.parities=set()
    def gate(self,kind,vs):
        vs=tuple(sorted(set(vs)))
        if len(vs)==1: return vs[0]
        key=(kind,vs)
        if key in self.gates: return self.gates[key]
        self.n+=1; q=self.n; add=self.s.add_clause
        if kind=="or":
            for v in vs: add([-v,q])
            add([*vs,-q])
        elif kind=="and":
            for v in vs: add([v,-q])
            add([-v for v in vs]+[q])
        else:
            a,b=vs
            for clause in ([-a,-b,-q],[a,b,-q],[a,-b,q],[-a,b,q]): add(clause)
        self.gates[key]=q
        return q
    def even(self,vs):
        vs=tuple(sorted(v for v,k in Counter(vs).items() if k%2))
        if not vs or vs in self.parities: return
        self.parities.add(vs)
        while len(vs)>2:
            vs=tuple(self.gate("xor",vs[j:j+2]) if vs[j]!=vs[j+1] else 0
                     for j in range(0,len(vs)-1,2))+ (vs[-1:] if len(vs)%2 else ())
            vs=tuple(v for v,k in Counter(vs).items() if v and k%2)
        if len(vs)==2:
            a,b=vs
            self.s.add_clause([-a,b]); self.s.add_clause([a,-b])
        elif vs: self.s.add_clause([-vs[0]])
    def partition(self,classes):
        # If the total cardinality is even, even occupied-class count is
        # equivalent to even total excess over the first point per class.
        classes=list(classes)
        direct=[self.gate("or",L) for L in classes] if (
            len(classes)<=sum(1 if len(L)==2 else 1+len(L) for L in classes if len(L)>1)
        ) else None
        if direct is not None:
            self.even(direct); return
        terms=[]
        for L in classes:
            if len(L)==2: terms.append(self.gate("and",L))
            elif len(L)>2: terms.extend([self.gate("or",L),*L])
        self.even(terms)

def test(label,P,H,allowance):
    begin=monotonic()
    Q=[(x,y,z) for x,y in P for z in range(H)]
    with Solver(name='cadical195') as s:
        E=Encoder(len(Q),s)
        for i in range(len(P)): s.add_clause(list(range(1+i*H,1+(i+1)*H)))
        E.even(range(1,len(Q)+1))
        E.even([E.gate("or",range(z+1,len(Q)+1,H)) for z in range(H)])
        # No assumptions on band endpoints, gaps, residue masks, or
        # use of the bounding heights: this is an inclusive slab search.
        def camera(a,b):
            pixels=defaultdict(list)
            for i,(x,y,z) in enumerate(Q,1): pixels[a*x+b*y,z].append(i)
            F={k:E.gate("or",L) for k,L in pixels.items()}
            E.even(F.values())  # generic slope in this camera
            T=sorted({t for t,z in F})
            D={prim((j,r-t)) for t,r in combinations(T,2)
               for j in range(1-H,H) if j}
            for q,c in sorted(D):
                lines=defaultdict(list)
                for (t,z),v in F.items(): lines[q*t+c*z].append(v)
                E.partition(lines.values())
        # Sparse exact line constraints: on a direction with only two
        # base pairs, all nontrivial lifted line classes have size two.
        blocks=defaultdict(list)
        for i,j in combinations(range(len(P)),2):
            dx=P[j][0]-P[i][0]; dy=P[j][1]-P[i][1]
            v=prim((dx,dy))
            g=dx//v[0] if v[0] else dy//v[1]
            blocks[v].append((i,j,g))
        for pairs in blocks.values():
            if len(pairs)!=2: continue
            slopes=defaultdict(list)
            for i,j,g in pairs:
                for z,w in product(range(H),repeat=2):
                    slopes[prim((g,w-z))].append(E.gate("and",(1+i*H+z,1+j*H+w)))
            for terms in slopes.values(): E.even(terms)
        for a,b in [(0,1),(1,0),(1,1),(1,-1)]: camera(a,b)
        def dot(p,u): return sum(t*v for t,v in zip(p,u))
        def count(A,u):
            a,b,c=u
            return len({a*x+b*y+c*z for x,y,z in A})
        def normalcuts(A):
            # One representative for no collisions (already encoded), one
            # per secant with only that collision direction, then all
            # intersections of two nonparallel secant-orthogonality planes.
            small=sorted({(a,b,c) for a,b,c in product(range(-4,5),range(-4,5),range(1,6))
                          if gcd(a,b,c)==1},key=lambda u:(sum(map(abs,u)),u))
            for u in small:
                if count(A,u)%2: yield u
            V=sorted({prim(tuple(b-a for a,b in zip(p,q))) for p,q in combinations(A,2)})
            for v in V:
                w=cross(v,(0,0,1)) if v[:2]!=(0,0) else (1,0,0)
                t=cross(w,v)
                B=1+max(dot(p,w) for p in A)-min(dot(p,w) for p in A)
                u=tuple(x+B*y for x,y in zip(w,t))
                if count(A,u)%2: yield u
            seen=set()
            for v,w in combinations(V,2):
                u=prim(cross(v,w))
                if u not in seen:
                    seen.add(u)
                    if count(A,u)%2: yield u
        loops=0; last=None
        while monotonic()-begin<allowance:
            s.conf_budget(1800)
            sat=s.solve_limited()
            if sat is False:
                print(label,H,"UNSAT, all", (2**H-1),"nonempty masks/site allowed;",
                      "separation rounds",loops,"last (u,m)",last,flush=True)
                return "unsat"
            if sat is None: continue
            model=set(s.get_model())
            A=[p for j,p in enumerate(Q,1) if j in model]
            assert len(A)%2==0
            cuts=set()
            for u in normalcuts(A):
                cuts.add(u)
                if len(cuts)==10: break
            if not cuts:
                print("CERTIFIED ALL-EVEN",label,H,A,flush=True)
                return "found"
            for u in sorted(cuts):
                C=defaultdict(list)
                for i,p in enumerate(Q,1): C[dot(p,u)].append(i)
                E.partition(C.values())
                last=(u,count(A,u))
            loops+=1
        print(label,H,"UNRESOLVED; separation rounds",loops,"last",last,flush=True)
        return "unknown"

for H,budget in [(4,4),(6,7),(8,12),(12,17),(16,18)]:
    for label,P in [("S14",S14),("S16",S16),("S18",S18),("A1",A1)]:
        if test(label,P,H,budget)=="found": raise SystemExit
```
