```python
from fractions import Fraction
from itertools import combinations, product
from math import prod
from collections import Counter
from shutil import which
from importlib.util import find_spec
import random
import numpy as np

print("Offline table tools:", {s:which(s) for s in ("gap","sage","magma")},
      {s:bool(find_spec(s)) for s in ("libgap","sage","gappy","mmgroup","cypari2")}, flush=True)

def result(name, n, G, counts):
    # In a doubly transitive group, the ordered-pair stabilizer K has
    # |G| Pr(Y=y) y(y-1)/(n(n-1)) elements with y fixed points.
    K = G//(n*(n-1))
    assert K*n*(n-1)==G and sum(counts.values())==K and min(counts)>=2 and counts[n]==1
    mass = {y:Fraction(c,K*y*(y-1)) for y,c in counts.items()}
    delta = sum(Fraction(c,K*y) for y,c in counts.items())
    mass[1] = 1-sum(y*p for y,p in mass.items())
    mass[0] = delta
    assert sum(mass.values())==1 and all(p>=0 and (G*p).denominator==1 for p in mass.values())
    print(name,"constituent degrees",[1,n-1],"|K|",K,"pair histogram",dict(sorted(counts.items())),
          "D",G*delta,"|G|",G,"delta",delta,"325D-89|G|",325*G*delta-89*G,flush=True)

def hs176():
    # The nontrivial suborbit of PSU3(5).2 in the Higman-Sims
    # degree-176 action is the 175 edges of the Hoffman-Singleton graph.
    A = [0]*50
    def vertex(t,i,j): return 25*t+5*(i%5)+j%5
    def join(x,y):
        A[x] |= 1<<y
        A[y] |= 1<<x
    for i,j in product(range(5), repeat=2):
        join(vertex(0,i,j),vertex(0,i,j+1))
        join(vertex(1,i,j),vertex(1,i,j+2))
        for k in range(5): join(vertex(0,i,j),vertex(1,k,i*k+j))
    edges = [(i,j) for i in range(50) for j in range(i+1,50) if A[i]>>j&1]
    assert len(edges)==175 and all(a.bit_count()==7 for a in A)
    assert all((A[i]&A[j]).bit_count()==1-((A[i]>>j)&1) for i,j in combinations(range(50),2))
    def bits(m):
        while m:
            t = m & -m
            yield t.bit_length()-1
            m ^= t
    # Enumerate graph automorphisms preserving the base edge as a set.
    # Common singleton cells are forced; split all other cells by adjacency.
    def enumerate_maps(cells, forced, p):
        while forced:
            i,j = forced.pop()
            if any(((A[i]>>u)^(A[j]>>v))&1 for u,v in p):
                return
            p.append((i,j))
            new = []
            for U,V in cells:
                U1,V1 = U&A[i], V&A[j]
                if U1.bit_count()!=V1.bit_count(): return
                for X,Y in ((U1,V1),(U^U1,V^V1)):
                    if not X: continue
                    if X & (X-1): new.append((X,Y))
                    else: forced.append((X.bit_length()-1,Y.bit_length()-1))
            cells = new
        if not cells:
            yield dict(p)
            return
        k = min(range(len(cells)),key=lambda j:cells[j][0].bit_count())
        U,V = cells[k]
        i = (U&-U).bit_length()-1
        tail = cells[:k]+cells[k+1:]
        for j in bits(V):
            X,Y = U^(1<<i),V^(1<<j)
            if X & (X-1):
                yield from enumerate_maps(tail+[(X,Y)],[(i,j)],p.copy())
            else:
                yield from enumerate_maps(tail,[(i,j),(X.bit_length()-1,Y.bit_length()-1)],p.copy())
    a,b = edges[0]
    rem = ((1<<50)-1) ^ (1<<a) ^ (1<<b)
    counts = Counter()
    for c,d in ((a,b),(b,a)):
        for p in enumerate_maps([(rem,rem)],[(a,c),(b,d)],[]):
            assert len(p)==50
            y = 1+sum((p[i]==i and p[j]==j) or (p[i]==j and p[j]==i) for i,j in edges)
            counts[y] += 1
    result("HS/PSU3(5).2",176,44352000,counts)

def co3276():
    from pysat.solvers import Solver
    from sympy.combinatorics import Permutation, PermutationGroup
    F = range(9)
    add = [[(x%3+y%3)%3+3*((x//3+y//3)%3) for y in F] for x in F]
    mul = [[(x%3*(y%3)-x//3*(y//3))%3+3*((x%3*(y//3)+x//3*(y%3))%3) for y in F] for x in F]
    conj = [x%3+3*(-(x//3)%3) for x in F]
    inv = [None]+[mul[x].index(1) for x in range(1,9)]
    def dot(x,y):
        s = 0
        for a,b in zip(x,y): s = add[s][mul[a][conj[b]]]
        return s
    def plus(x,t,y): return tuple(add[a][mul[t][b]] for a,b in zip(x,y))
    def norm(x): return tuple(mul[inv[next(a for a in x if a)]][b] for b in x)
    P = [x for x in product(F,repeat=4) if next((a for a in x if a),0)==1 and dot(x,x)==0]
    pos = {p:i for i,p in enumerate(P)}
    lines = set()
    for i,x in enumerate(P):
        seen = {i}
        for j in range(i+1,len(P)):
            if j in seen or dot(x,P[j]): continue
            L = tuple(sorted([j]+[pos[norm(plus(x,t,P[j]))] for t in F]))
            seen.update(L)
            lines.add(L)
    lines = sorted(lines)
    pencil = [[] for _ in P]
    pair = {}
    for k,L in enumerate(lines):
        for i in L: pencil[i].append(k+1)
        for i,j in combinations(L,2): pair[i,j]=pair[j,i]=k
    assert len(P)==280 and len(lines)==112 and all(len(s)==4 for s in pencil)
    def lineperm(p): return [pair[p[L[0]],p[L[1]]] for L in lines]
    clauses = []
    for four in pencil:
        for three in combinations(four,3): clauses.extend((list(three),[-v for v in three]))
    with Solver(bootstrap_with=clauses) as solver:
        assert solver.solve()
        half = tuple(sorted(x-1 for x in solver.get_model() if x>0))
    assert len(half)==56
    gen = []
    test = P.copy()
    random.Random(275).shuffle(test)
    for v in test:
        gen.append(lineperm([pos[norm(plus(x,mul[3][dot(x,v)],v))] for x in P]))
        if len(gen)>=6 and PermutationGroup([Permutation(g) for g in gen]).order()==3265920: break
    else: raise ArithmeticError("transvections did not generate PSU4(3)")
    halves = [half]
    idx = {half:0}
    def image(g,s): return tuple(sorted(g[x] for x in s))
    for s in halves:
        for g in gen:
            z = image(g,s)
            if z not in idx:
                idx[z] = len(halves)
                halves.append(z)
    assert len(halves)==162
    # Co3 is doubly transitive, with point stabilizer McL.2 and
    # ordered-pair stabilizer PSU4(3).2. Identify WHICH outer automorphism
    # acts on the 162 hemisystems rather than guessing an extension.
    admitted = []
    for field,t in product(range(2),(1,3,2,6)):
        p = []
        for x in P:
            z = tuple(conj[a] for a in x) if field else x
            p.append(pos[norm((mul[t][z[0]],)+z[1:])])
        g = lineperm(p)
        if image(g,half) in idx:
            admitted.append((field,t))
            if (field,t)!=(0,1): ext = g
    print("Co3 pair stabilizer: PΓU/PSU cosets preserving the hemisystem orbit:",admitted,flush=True)
    assert len(admitted)==2
    gen.append(ext)
    gg = [Permutation(g+[112+idx[image(g,s)] for s in halves]) for g in gen]
    K = PermutationGroup(gg)
    K.schreier_sims()
    ts = [np.array([a.array_form for a in tr.values()],dtype=np.uint16) for tr in K.basic_transversals]
    lens = list(map(len,ts))
    assert prod(lens)==6531840
    k = min(range(len(ts)+1),key=lambda j:max(prod(lens[:j]),prod(lens[j:])))
    def compose(ts):
        a = np.arange(274,dtype=np.uint16)[None,:]
        for t in ts: a = a[:,t].reshape(-1,274)
        return a
    A,B = compose(ts[:k]),compose(ts[k:])
    if len(A)>len(B): A,B = B,A
    B = np.argsort(B,axis=1).astype(np.uint16)
    hist = np.zeros(277,dtype=np.int64)
    for a in A:
        hist += np.bincount(2+np.count_nonzero(B==a,axis=1),minlength=277)
    result("Co3/McL.2",276,495766656000,{y:int(c) for y,c in enumerate(hist) if c})

hs176()
co3276()
```
