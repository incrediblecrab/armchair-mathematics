```python
from fractions import Fraction
from collections import Counter
from math import gcd, lcm
from random import Random
import numpy as np

def adj(n, edges):
    M = np.zeros((n, n), dtype=object)
    for i, j, a, b in edges:
        M[i,j], M[j,i] = a, b
    return M

def simple(n, edges):
    return adj(n, [(i,j,1,1) for i,j in edges])

def diagonal_fold():
    D = simple(6, [(0,1),(1,2),(2,3),(3,4),(3,5)])
    A = simple(5, [(0,1),(1,2),(2,3),(3,4)])
    mate = [5*(i if i<4 else 9-i)+4-j for i in range(6) for j in range(5)]
    orb = [sorted({i,mate[i]}) for i in range(30) if i<=mate[i]]
    def fold(M):
        return np.array([[sum(M[i,J[0]] for i in I) for J in orb] for I in orb], dtype=object)
    return fold(np.kron(D,np.eye(5,dtype=object))), fold(np.kron(np.eye(6,dtype=object),A))

def sweep(name, G, F, h, h1, lines):
    n = len(G)
    A = G+F
    side, ds, queue = {0:0}, {0:Fraction(1)}, [0]
    for i in queue:
        for j in range(n):
            if A[i,j]:
                dj = ds[i]*Fraction(A[i,j], A[j,i])
                if j not in side:
                    side[j], ds[j] = 1-side[i], dj
                    queue.append(j)
                assert ds[j]==dj and side[i]!=side[j]
    scale = lcm(*(x.denominator for x in ds.values()))
    ds = [int(ds[i]*scale) for i in range(n)]
    d = np.array([a//gcd(*ds) for a in ds], dtype=object)
    levels = sorted(set(d))
    word = [i for t in range(2*(h+h1)) for i in range(n) if side[i]==t%2]
    # At every active k the Gamma arrows enter, even in the white block.
    # A positive max-log Y uses [-b_kj]_+=Gamma_kj; a negative one uses Delta_kj.
    nbr = {s:[[(j,M[k,j]) for j in range(n) if M[k,j]] for k in range(n)]
           for s,M in [(1,G),(-1,F)]}
    I = np.eye(n,dtype=object)

    def chamber(x,v,lo):
        C = I.copy()  # row k is the linear form of the current independent log Y_k
        hi = Fraction(1)
        left, right, signs = {}, {}, []
        nc = Counter()
        for e,k in enumerate(word):
            c = C[k].copy()
            a,b = int(c@x),int(c@v)
            val = a*lo.denominator+b*lo.numerator
            assert val or b, ("line lies in a wall", e)
            s = (1 if val>0 else -1) if val else (1 if b>0 else -1)
            assert gcd(*c)==1 and gcd(*(d*c))==d[k]
            if not val or s*b<0:
                normal = tuple(c if next(z for z in c if z)!=-abs(next(z for z in c if z)) else -c)
                if not val:
                    left[e] = normal
                if s*b<0:
                    root = Fraction(-a,b)
                    assert root>lo
                    if root<hi:
                        hi, right = root, {}
                    if root==hi:
                        right[e] = normal
            nc[d[k]] += int(s>0)
            signs.append(s)
            for j,m in nbr[s][k]:
                C[j] += m*c
            C[k] = -c
        assert np.array_equal(C,I), ("independent Y linearization did not return", name, lo)
        return hi, left, right, signs, tuple(nc[a] for a in levels)

    rng = Random(172910)
    hist, totals, examples = Counter(), set(), {}
    intervals = nongeneric_crossings = 0
    for line in range(lines):
        x,v = [np.array([rng.randint(-10**8,10**8) for _ in range(n)],dtype=object)
               for _ in range(2)]
        lo, prev = Fraction(-1), None
        while lo<1:
            hi,left,right,signs,counts = chamber(x,v,lo)
            intervals += 1
            totals.add(counts)
            if prev is not None:
                oldright,olds = prev
                assert left.keys()==oldright.keys()
                normals = set(left.values()) | set(oldright.values())
                if len(normals)!=1:
                    nongeneric_crossings += 1
                else:
                    normal = next(iter(normals))
                    level = gcd(*(d*np.array(normal,dtype=object)))
                    assert all(d[word[e]]==level for e in left)
                    changes = [e for e in range(len(word)) if signs[e]!=olds[e]]
                    assert changes and set(changes)<=left.keys()
                    gains = [word[e] for e in changes if signs[e]>0]
                    losses = [word[e] for e in changes if signs[e]<0]
                    hist[level,len(gains),len(losses)] += 1
                    if len(gains)!=len(losses):
                        print("UNBALANCED independent-Y facet",name,"x,v",tuple(x),tuple(v),
                              "parameter",lo,"normal",normal,"gains/losses",gains,losses,flush=True)
                    if level not in examples or (examples[level][-1]==False and Counter(gains)!=Counter(losses)):
                        examples[level] = (line,str(lo),normal,tuple(gains),tuple(losses),
                                           Counter(gains)!=Counter(losses))
            prev,lo = (right,signs),hi
    print(name, "lines/strict intervals/certified facets/higher-codim crossings:",
          lines,intervals,sum(hist.values()),nongeneric_crossings)
    print("  (symmetrizer,gains,losses): multiplicity", sorted(hist.items()))
    print("  levels",levels,"red subtotals",sorted(totals),"prediction",h*n)
    for level,ex in sorted(examples.items()):
        print("  example level",level,"(line,parameter,primitive normal,gaining vertices,losing vertices,vertex transfer)",ex)

sweep("rank-5 three levels",
      adj(5,[(0,1,1,1),(1,2,2,1),(3,4,3,1)]),
      adj(5,[(0,4,1,1),(1,3,1,3),(2,4,1,2)]),6,6,12)
sweep("rank-9 mixed",
      simple(9,[(0,1),(1,2),(2,3),(3,4),(5,6),(5,7),(5,8)]),
      simple(9,[(0,6),(6,4),(1,5),(5,3),(7,2),(2,8)]),6,4,12)
sweep("rank-17 diagonal fold",*diagonal_fold(),10,6,12)
```
