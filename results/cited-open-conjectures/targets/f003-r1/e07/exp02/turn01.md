```python
from collections import Counter
from itertools import product
from math import factorial, gcd, lcm, prod
import shutil
import subprocess

gap = shutil.which("gap")
if gap:
    script = r"""
if LoadPackage("primgrp") = fail then
  Print("NO PRIMITIVE CATALOGUE\n");
else
  (function()
    local d,i,g,m,s,b,c,k,r,f,n,rows,counts,skip,q;
    counts := [0,0,0,0,0,0,0];
    skip := [604800]; # J2; also skip the previously excluded PSL(2,q)
    for q in [4..160] do
      if IsPrimePowerInt(q) then
        AddSet(skip,q*(q^2-1)/Gcd(2,q-1));
      fi;
    od;
    for d in [2..128] do
      for i in [1..NrPrimitiveGroups(d)] do
        g := PrimitiveGroup(d,i);
        s := Size(g);
        if s>2000000 or s mod (12*d)<>0 or s in skip then continue; fi;
        if not IsSimpleGroup(g) then continue; fi;
        counts[1] := counts[1]+1;
        m := Stabilizer(g,1);
        if not ForAny(AbelianInvariants(m),n->n mod 3=0) then continue; fi;
        counts[2] := counts[2]+1;
        Print("C3 quotient: ",[d,i,s,Size(m)],"\n");
        for k in ConjugacyClasses(m) do
          if Size(k)<>4 then continue; fi;
          c := Representative(k);
          if Order(c)=3 or Order(c) mod 3<>0 then continue; fi;
          counts[3] := counts[3]+1;
          b := AsList(k);
          if Size(Action(m,b,OnPoints))<>12 or
             Order(Permutation(c,b,OnPoints))<>3 then continue; fi;
          counts[4] := counts[4]+1;
          if 4*Size(Centralizer(g,c))<>Size(m) then continue; fi;
          counts[5] := counts[5]+1;
          f := d-NrMovedPoints(c);
          Print("centralizer survivor [degree,id,orderG,orderC,fixedBlocks]: ",
                [d,i,s,Order(c),f],"\n");
          if f<>1 then continue; fi;
          counts[6] := counts[6]+1;
          r := AsList(ConjugacyClass(g,c));
          rows := Size(Set(List(r,y->c^(y^-1))));
          Print("row [distinct,required]: ",[rows,4*d],"\n");
          if rows=4*d then
            counts[7] := counts[7]+1;
            Print("LATIN HOST ",[d,i,Order(c),c],"\n");
          fi;
        od;
      od;
    od;
    Print("CATALOGUE DONE: [order-compatible actions,C3 quotients,",
          "eligible size-four M-classes,A4 images,exact centralizers,",
          "one fixed block,latin] = ",counts,"\n");
  end)();
fi;
QUIT;
"""
    result = subprocess.run([gap, "-q", "-b", "-T"], input=script, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    if "CATALOGUE DONE:" in result.stdout:
        raise SystemExit

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Catalogue-independent necessary condition. On B=c^M, the four
# translations generate a transitive A4 on B. Thus c^3 centralizes all
# four, and all four have the same cube (they are conjugate under <B>).
# Hence M <= C_G(c^3); equality follows from maximality, simplicity,
# and c^3 != 1. Necessarily |c^G| = 4 |(c^3)^G|.
def partitions(n, top=None):
    if n == 0:
        yield ()
    else:
        for i in range(1, min(n, n if top is None else top) + 1):
            for tail in partitions(n-i, i):
                yield (i,) + tail

def altclass(p):
    split = len(set(p)) == len(p) and all(j % 2 for j in p)
    size = factorial(sum(p)) // prod(j**k * factorial(k) for j,k in Counter(p).items())
    return size // (1 + split), 1 + split

for n in range(7, 11):
    small = []
    for p in partitions(n):
        if (n-len(p)) % 2:
            continue
        o = lcm(*p)
        if o == 3 or o % 3:
            continue
        s, mult = altclass(p)
        if s <= 512:
            cube = tuple(j//gcd(j,3) for j in p for _ in range(gcd(j,3)))
            small.append((p,o,s,mult,altclass(cube)[0]))
    print("A"+str(n), "(type,order,classSize,multiplicity,cubeClassSize)", small, flush=True)

def class_screen(name, generators, expected):
    n = len(generators[0])
    gs = np.array(generators, dtype=np.uint8)
    G = PermutationGroup([Permutation(g.tolist()) for g in gs])
    assert G.order() == expected, (name,G.order(),expected)
    levels = [np.array([t.array_form for t in level.values()], dtype=np.uint8)
              for level in G.basic_transversals]
    base = np.array(G.base, dtype=int)
    assert n**len(base) <= 2**64
    invgs = np.argsort(gs,axis=1)
    needed = np.unique(np.concatenate([base]+[h[base] for h in invgs]))
    basecols = np.searchsorted(needed,base)
    E = needed.astype(np.uint8)[None,:]
    for lev in reversed(levels):
        Y = np.empty((len(lev)*len(E),len(needed)),dtype=np.uint8)
        for i,t in enumerate(lev):
            Y[i*len(E):(i+1)*len(E)] = t[E]
        E = Y
    assert len(E) == expected
    def keys(a):
        v = np.zeros(len(a),dtype=np.uint64)
        for col in a.T:
            v *= n
            v += col
        return v
    raw = keys(E[:,basecols])
    ix = np.argsort(raw).astype(np.int32)
    sortedkeys = raw[ix]
    assert np.all(sortedkeys[1:] != sortedkeys[:-1])
    edges = np.empty((expected,len(gs)),dtype=np.int32)
    for j,(g,h) in enumerate(zip(gs,invgs)):
        k = keys(g[E[:,np.searchsorted(needed,h[base])]])
        pos = np.searchsorted(sortedkeys,k)
        assert np.array_equal(sortedkeys[pos],k)
        edges[:,j] = ix[pos]
    graph = csr_matrix((np.ones(edges.size,dtype=bool), edges.ravel(),
                        np.arange(0,edges.size+1,len(gs),dtype=np.int32)),
                       shape=(expected,expected))
    nc, labels = connected_components(graph,directed=True,connection="strong")
    sizes = np.bincount(labels)
    reps = np.unique(labels,return_index=True)[1]
    def element(idx):
        x = np.arange(n,dtype=np.uint8)
        for level in reversed(levels):
            idx,j = divmod(idx,len(level))
            x = level[j][x]
        return x
    def order(x):
        seen = set()
        o = 1
        for i in range(n):
            if i in seen:
                continue
            j,k = i,0
            while j not in seen:
                seen.add(j)
                j,k = int(x[j]),k+1
            o = lcm(o,k)
        return o
    small = Counter()
    for a in np.flatnonzero(sizes <= 512):
        x = element(int(reps[a]))
        assert np.array_equal(x[base], E[reps[a],basecols])
        o = order(x)
        if o==3 or o%3:
            continue
        z = x[x[x]]
        zk = keys(z[base][None,:])[0]
        j = np.searchsorted(sortedkeys,zk)
        assert sortedkeys[j]==zk
        s,d = int(sizes[a]),int(sizes[labels[ix[j]]])
        small[o,s,d] += 1
        if s == 4*d:
            C = [element(int(i)) for i in np.flatnonzero(labels==a)]
            rows = {y[x[np.argsort(y)]].tobytes() for y in C}
            print("CUBE FIBER FOUR",name,"order,blocks,row,required",o,d,len(rows),s,
                  "representative",x.tolist(),flush=True)
    print(name,"order",expected,"classes",nc,
          "(order,classSize,cubeClassSize):multiplicity",dict(sorted(small.items())),flush=True)

def projective3(q):
    if q==4:
        def add(a,b): return a^b
        def mul(a,b):
            v = (a if b&1 else 0)^((a<<1) if b&2 else 0)
            return v^(7 if v&4 else 0)
    else:
        def add(a,b): return (a+b)%q
        def mul(a,b): return a*b%q
    iv = {a:next(b for b in range(1,q) if mul(a,b)==1) for a in range(1,q)}
    def norm(p):
        t = iv[next(x for x in p if x)]
        return tuple(mul(t,x) for x in p)
    pts = sorted({norm(p) for p in product(range(q),repeat=3) if any(p)})
    ids = {p:i for i,p in enumerate(pts)}
    maps = [lambda x,y,z:(y,z,x),lambda x,y,z:(add(x,y),y,z)]
    if q==4:
        maps.append(lambda x,y,z:(add(x,mul(2,y)),y,z))
    return [[ids[norm(f(*p))] for p in pts] for f in maps]

for q in (3,4,5,7):
    class_screen(f"PSL3({q})",projective3(q),q**3*(q**3-1)*(q**2-1)//gcd(3,q-1))
```
