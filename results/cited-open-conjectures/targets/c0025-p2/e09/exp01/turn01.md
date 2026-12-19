```python
from fractions import Fraction
from itertools import combinations, product
from math import prod
from shutil import which
import subprocess

def scan_tables():
    gap = which("gap")
    if not gap:
        return False
    source = r'''
if LoadPackage("ctbllib") = fail then Print("NO CTBLLIB\n"); QUIT_GAP(0); fi;
Scan := function(name)
    local t, mx, irr, sz, k, h, f, u, v, pi, mult, inds, z, d, i, j;
    t := CharacterTable(name);
    if t = fail then Print("NO TABLE ",name,"\n"); return; fi;
    mx := Maxes(t);
    if mx = fail then Print("NO MAXES ",name,"\n"); return; fi;
    irr := Irr(t); sz := SizesConjugacyClasses(t);
    for k in [1..Length(mx)] do
        h := CharacterTable(mx[k]);
        if h = fail then Print("NO SUBTABLE ",name," ",k," ",mx[k],"\n"); continue; fi;
        f := GetFusionMap(h,t);
        if f = fail then Print("NO FUSION ",name," ",k," ",mx[k],"\n"); continue; fi;
        u := SizesConjugacyClasses(h);
        v := List(sz,x->0);
        for j in [1..Length(f)] do v[f[j]] := v[f[j]] + u[j]; od;
        pi := List([1..Length(sz)],i->Size(t)*v[i]/(sz[i]*Size(h)));
        if pi[1] <> Size(t)/Size(h) or not ForAll(pi,x->IsInt(x) and x>=0)
           or Sum([1..Length(sz)],i->sz[i]*pi[i]) <> Size(t) then Error("bad fixed-point counts"); fi;
        mult := List(irr,c->Sum([1..Length(f)],j->u[j]*c[f[j]])/Size(h));
        if not ForAll(mult,x->IsInt(x) and x>=0) then Error("bad multiplicity"); fi;
        if Maximum(mult)>1 then continue; fi;
        inds := Positions(mult,1);
        if List([1..Length(sz)],i->Sum(inds,j->irr[j][i])) <> pi then Error("bad decomposition"); fi;
        z := Positions(pi,0); d := Sum(sz{z});
        Print("ACTION ",Identifier(t)," ",k," ",mx[k]," index=",pi[1],
              " constituents=",inds," degrees=",List(inds,j->irr[j][1]),
              " D=",d," |G|=",Size(t)," delta=",d/Size(t)," gap=",325*d-89*Size(t),"\n");
        if 325*d<89*Size(t) or [name,pi[1]] in [["McL",275],["Suz",1782],["Co2",2300],["Ru",4060]] then
            Print("ZERO ",name," ",mx[k]," ",List(z,i->[ClassNames(t)[i],sz[i]]),"\n");
        fi;
    od;
end;;
for nm in ["McL","Suz","Co2","Ru","M11","M12","M22","M23","M24","J1","J2","J3","J4","HS",
           "He","Co3","Co1","Fi22","Fi23","Fi24'","HN","Ly","Th","ON","B","M"] do Scan(nm); od;
Print("SCAN END\n");
QUIT_GAP(0);
'''
    try:
        r = subprocess.run([gap, "-r", "-q", "-b", "-T", "-x", "10000"],
                           input=source, text=True, capture_output=True, timeout=165)
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode() if isinstance(e.stdout, bytes) else e.stdout)
        print("GAP scan timed out")
        return False
    print(r.stdout, end="")
    if r.stderr:
        print(r.stderr[-3000:])
    return "SCAN END" in r.stdout and "ACTION McL" in r.stdout

def mcl_without_tables():
    # The suborbits of PSU4(3) on the McLaughlin graph are the central
    # vertex, the 112 generators of H(3,9), and 162 Segre hemisystems.
    import random
    import numpy as np
    from pysat.solvers import Solver
    from sympy.combinatorics import Permutation, PermutationGroup

    F = range(9)  # a+bi encoded as a+3b, i^2=-1
    add = [[(x%3+y%3)%3 + 3*((x//3+y//3)%3) for y in F] for x in F]
    mul = [[(x%3*(y%3)-x//3*(y//3))%3 + 3*((x%3*(y//3)+x//3*(y%3))%3)
            for y in F] for x in F]
    conj = [x%3 + 3*(-(x//3)%3) for x in F]
    inv = [None] + [mul[x].index(1) for x in range(1,9)]
    def dot(x,y):
        s = 0
        for a,b in zip(x,y):
            s = add[s][mul[a][conj[b]]]
        return s
    def axpy(x,t,y):
        return tuple(add[a][mul[t][b]] for a,b in zip(x,y))
    def norm(x):
        return tuple(mul[inv[next(a for a in x if a)]][b] for b in x)
    P = [x for x in product(F,repeat=4) if next((a for a in x if a),0)==1 and dot(x,x)==0]
    assert len(P)==280
    idx = {x:i for i,x in enumerate(P)}
    lines = set()
    for i,x in enumerate(P):
        seen = {i}
        for j in range(i+1,len(P)):
            if j in seen or dot(x,P[j]):
                continue
            L = tuple(sorted([j]+[idx[norm(axpy(x,t,P[j]))] for t in F]))
            assert len(set(L)) == 10
            lines.add(L)
            seen.update(L)
    lines = sorted(lines)
    assert len(lines)==112
    pencil = [[] for _ in P]
    pair = {}
    for k,L in enumerate(lines):
        for i in L:
            pencil[i].append(k+1)
        for i,j in combinations(L,2):
            pair[i,j] = pair[j,i] = k
    clauses = []
    for four in pencil:
        assert len(four)==4
        for three in combinations(four,3):
            clauses.extend((list(three),[-a for a in three]))
    with Solver(bootstrap_with=clauses) as solver:
        assert solver.solve()
        half = tuple(sorted(a-1 for a in solver.get_model() if a>0))
    assert len(half)==56
    gen = []
    order = 3265920
    points = list(P)
    random.Random(275).shuffle(points)
    for v in points:
        p = [idx[norm(axpy(x,mul[3][dot(x,v)],v))] for x in P]
        gen.append([pair[p[L[0]],p[L[1]]] for L in lines])
        if len(gen)>=6 and PermutationGroup([Permutation(g) for g in gen]).order()==order:
            break
    else:
        raise ArithmeticError("transvections failed to generate PSU4(3)")
    halves = [half]
    lookup = {half:0}
    hgens = [[] for g in gen]
    for h in halves:
        for i,g in enumerate(gen):
            b = tuple(sorted(g[x] for x in h))
            if b not in lookup:
                lookup[b] = len(halves)
                halves.append(b)
            hgens[i].append(lookup[b])
    print("McL stabilizer: order",order,"line orbit",len(lines),"hemisystem orbit",len(halves),flush=True)
    assert len(halves)==162
    gs = [Permutation(g+[112+x for x in h]) for g,h in zip(gen,hgens)]
    H = PermutationGroup(gs)
    H.schreier_sims()
    trans = [np.array([a.array_form for a in t.values()],dtype=np.uint16)
             for t in H.basic_transversals]
    lengths = [len(t) for t in trans]
    assert prod(lengths)==order
    cut = min(range(len(trans)+1),key=lambda j:max(prod(lengths[:j]),prod(lengths[j:])))
    def compose(ts):
        a = np.arange(274,dtype=np.uint16)[None,:]
        for t in ts:
            a = a[:,t].reshape(-1,274)
        return a
    A,B = compose(trans[:cut]),compose(trans[cut:])
    if len(A)>len(B):
        A,B = B,A
    B = np.argsort(B,axis=1).astype(np.uint16)
    hist = np.zeros(276,dtype=np.int64)
    for a in A:
        # Products have one central fixed point, plus coincidences of
        # the two factors after inverting one of them.
        hist += np.bincount(1+np.count_nonzero(B==a,axis=1),minlength=276)
    counts = {y:int(c) for y,c in enumerate(hist) if c}
    assert sum(counts.values())==order and counts[275]==1
    assert sum(y*c for y,c in counts.items())==3*order
    delta = 1-sum(Fraction(c,order*y) for y,c in counts.items())
    size = 275*order
    D = delta*size
    assert D.denominator==1
    print("McL/PSU4(3) point-stabilizer histogram (fixed vertices : elements)",counts)
    print("McL/PSU4(3) D =",D,"|G| =",size,"delta =",delta,"325D-89|G| =",325*D-89*size)

if not scan_tables():
    mcl_without_tables()
```
