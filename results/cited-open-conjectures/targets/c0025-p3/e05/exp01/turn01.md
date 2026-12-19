```python
import base64
import itertools
import random
import shutil
import subprocess
import zlib
from collections import Counter

def gap_test():
    if not shutil.which("gap"):
        return False
    script = r'''
if LoadPackage("primgrp") <> fail then
  gs := AllPrimitiveGroups(DegreeOperation,416,Size,251596800);;
  if Length(gs) > 0 then
    G := gs[1];; H := Stabilizer(G,1);;
    Print("group ",Size(G)," stabilizer ",Size(H)," simple ",IsSimpleGroup(H),
          " subdegrees ",SortedList(List(Orbits(H,[1..416]),Length)),"\n");
    cs := ConjugacyClasses(G);;
    rows := List(cs,c->[Order(Representative(c)),Size(c),
                         416-NrMovedPoints(Representative(c))]);;
    d := Sum(Filtered(rows,r->r[3]=0),r->r[2]);;
    Print("order, class size, fixed points: ",SortedList(rows),"\n");
    if Sum(rows,r->r[2])=Size(G) and
       Sum(rows,r->r[2]*r[3])=Size(G) then
      Print("EXACT D=",d," delta=",d/Size(G)," gap=",d/Size(G)-89/325,"\n");
    fi;
  fi;
fi;
QUIT;
'''
    try:
        p = subprocess.run(["gap", "-q", "-b", "-T"], input=script, text=True,
                           capture_output=True, timeout=100)
        print(p.stdout, p.stderr[-500:], flush=True)
        return "EXACT D=" in p.stdout
    except subprocess.TimeoutExpired:
        return False

def geometric_generators():
    import numpy as np
    from sympy.combinatorics import Permutation, PermutationGroup

    def mul(a,b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & 16:
                a ^= 19
        return r

    M = [[mul(a,b) for b in range(16)] for a in range(16)]
    conj = [M[M[a][a]][M[a][a]] for a in range(16)]
    def dot(u,v):
        return M[u[0]][conj[v[0]]] ^ M[u[1]][conj[v[1]]] ^ M[u[2]][conj[v[2]]]

    points = ([(1,a,b) for a,b in itertools.product(range(16), repeat=2)] +
              [(0,1,b) for b in range(16)] + [(0,0,1)])
    iso = [u for u in points if dot(u,u)==0]
    non = [u for u in points if dot(u,u)!=0]
    polar = [sum(1<<j for j,v in enumerate(iso) if dot(u,v)==0) for u in non]
    perps = [{j for j,v in enumerate(non) if dot(u,v)==0} for u in non]
    triangles = [polar[i] | polar[j] | polar[k]
                 for i in range(len(non)) for j in sorted(perps[i]) if j>i
                 for k in sorted(perps[i] & perps[j]) if k>j]
    n = len(triangles)
    assert (len(iso),len(non),n,len(set(triangles))) == (65,208,416,416)
    A = np.array([[(u&v).bit_count()==3 for v in triangles] for u in triangles])
    assert np.all(A.sum(axis=1)==100)
    B = A.astype(np.int16)
    assert np.array_equal(B@B,80*np.eye(n,dtype=int)+16*B+20)
    nbr = [sum(1<<int(j) for j in np.flatnonzero(row)) for row in A]

    # Precompute a source individualization/refinement path. Replaying a split
    # on the target rejects an image as soon as its intersection sizes differ.
    def pieces(cell, splitter):
        mask = sum(1<<j for j in splitter)
        d = {}
        for j in cell:
            d.setdefault((nbr[j]&mask).bit_count(), []).append(j)
        keys = sorted(d)
        return (tuple((k,len(d[k])) for k in keys), [tuple(d[k]) for k in keys])

    def single(P,i,x):
        rest = tuple(y for y in P[i] if y!=x)
        P[i] = (x,)
        P.append(rest)

    start = [tuple(range(n))]
    P = start.copy()
    plan = []
    while len(P)<n:
        i = min((i for i,c in enumerate(P) if len(c)>1),key=lambda j:len(P[j]))
        single(P,i,P[i][0])
        splits = []
        while True:
            old = len(P)
            for s in sorted(range(old),key=lambda j:len(P[j])):
                for t in range(len(P)):
                    if len(P[t])<=1:
                        continue
                    shape,parts = pieces(P[t],P[s])
                    if len(parts)>1:
                        splits.append((s,t,shape))
                        P[t]=parts[0]
                        P.extend(parts[1:])
            if len(P)==old:
                break
        plan.append((i,splits))
    source = [c[0] for c in P]
    rng = random.Random(416)
    def iso_search(Q,depth):
        if depth==len(plan):
            p = np.empty(n,dtype=np.intp)
            p[source] = [c[0] for c in Q]
            return p if np.array_equal(A,A[np.ix_(p,p)]) else None
        i,splits = plan[depth]
        opts = list(Q[i])
        rng.shuffle(opts)
        for x in opts:
            R=Q.copy()
            single(R,i,x)
            for s,t,want in splits:
                shape,parts=pieces(R[t],R[s])
                if shape!=want:
                    break
                R[t]=parts[0]
                R.extend(parts[1:])
            else:
                p=iso_search(R,depth+1)
                if p is not None:
                    return p
        return None

    print("G2(4) graph constructed; refinement base length",len(plan),flush=True)
    gens=[]
    for _ in range(8):
        a,b = (iso_search(start,0) for _ in range(2))
        assert a is not None and b is not None
        g = np.argsort(a)[np.argsort(b)[a[b]]]
        gens.append(Permutation(g.tolist()))
        G = PermutationGroup(gens)
        order = int(G.order())
        print("commutator subgroup generated so far:",order,flush=True)
        if order==251596800:
            break
    assert order==251596800 and G.is_transitive()
    H = G.stabilizer(0)
    print("stabilizer order",H.order(),"subdegrees",sorted(map(len,H.orbits())),flush=True)
    assert H.order()==604800 and sorted(map(len,H.orbits()))==[1,100,315]
    blob = np.array([g.array_form for g in gens],dtype="<u2").tobytes()
    print("416-image generators, little-endian uint16, zlib+base85:")
    print(base64.b85encode(zlib.compress(blob,9)).decode())

if not gap_test():
    geometric_generators()
```
