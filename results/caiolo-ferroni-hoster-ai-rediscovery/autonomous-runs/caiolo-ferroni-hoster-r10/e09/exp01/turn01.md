```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial, frexp, lcm, prod, sqrt
import os, pickle, tempfile, time
import numpy as np
import sympy as sp

start = time.monotonic()

def compile_transform(n):
    r = n - 4
    bits = (factorial(n) << n).bit_length() + 2
    X = 1 << bits
    D = [(-1)**u * ((X**(u+1)-1)//(X-1)) for u in range(r+1)]
    V = [(-X)**u for u in range(r+1)]

    # Number of orders on distinguishable elements of successive blocks
    # in which the block minima increase. Each rank-selected chain has
    # exactly one such maximal refinement per total ordering of E.
    @cache
    def increasing(b):
        if not b:
            return 1
        return comb(sum(b)-1, b[0]-1)*factorial(b[0])*increasing(b[1:])

    @cache
    def prefix(b):
        if not b:
            return 1
        s, j = sum(b), len(b)
        return -sum(D[j-i]*comb(s, sum(b[:i]))*increasing(b[i:])*prefix(b[:i])
                    for i in range(j))

    # Every dual hyperplane omits a primal circuit, hence >=3 elements.
    # Place the two unforced extra elements in blocks i,j (1-based);
    # the final block also has two forced extras.
    W = {}
    for i in range(r, 0, -1):
        for j in range(r, i-1, -1):
            b = tuple(1+(k==i)+(k==j)+2*(k==r) for k in range(1, r+1))
            s = [0]
            for z in b:
                s.append(s[-1]+z)
            e = [v-k for k,v in enumerate(s)]
            # n! times the flag's contribution to (D^{-1}V)[bottom,top].
            f = sum((V[r-k]-D[r-k])*comb(n,s[k])*increasing(b[k:])*prefix(b[:k])
                    for k in range(r))
            # Dual word zeros: u+1,v+2,n-1,n. At a zero, choose an unused
            # member of the current flat; at each one, choose from the new block.
            # Invert the flag-to-word transform once, on the linear functional.
            rhs = Fraction(f, 2*prod(b))
            for u in range(i,r+1):
                for v in range(max(j,u),r+1):
                    if (u,v) != (i,j):
                        rhs -= e[u]*(e[v]-1)*W[u,v]
            W[i,j] = rhs/(e[i]*(e[j]-1))
    den = lcm(*(w.denominator for w in W.values()))
    wi = {(u,v): int(w*den) for (u,v),w in W.items()}

    # Primal jumps 1,2,J,K reverse-complement to those four dual zeros.
    C = {}
    fac = [factorial(i) for i in range(n+1)]
    for p in range(3,n-1):
        for line in range(2,p):
            z = 0
            for J in range(3,line+2):
                first = fac[line-2]//fac[line+1-J]
                for K in range(J+1,p+2):
                    second = fac[p-J]//fac[p+1-K]
                    z += first*second*fac[n-K]*wi[n-K,n-1-J]
            C[line,p] = line*(line-1)*(p-line)*(n-p)*z
    return bits, den*fac[n], C

def decode(n, table, sig):
    bits, den, C = table
    a, rem = divmod(sum(C[l,p]*k for l,p,k in sig),den)
    assert rem == 0 and a > 0
    mask = (1<<bits)-1
    h = []
    for _ in range(n-4):
        h.append(a & mask)
        a >>= bits
    assert a == 0 and h == h[::-1]
    d = n-5
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    assert all(c >= 0 for c in g) and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def separators(g):
    roots = np.roots(np.array(g[::-1],dtype=float)/max(g))
    if any(abs(z.imag)>1e-8*max(1,abs(z.real)) or z.real>=0 for z in roots):
        return ()
    a = sorted(-z.real for z in roots)
    out = []
    for left,right in zip(a,a[1:]):
        v = sqrt(left*right)
        step = 2.0**(frexp(v)[1]-5)
        out.append(-Fraction.from_float(round(v/step)*step))
    return tuple(out)

def separates(g, cuts):
    if len(cuts) != len(g)-2 or not all(a>b for a,b in zip((0,)+cuts,cuts)):
        return False
    for j,t in enumerate(cuts,1):
        v, scale = g[-1], 1
        for c in reversed(g[:-1]):
            scale *= t.denominator
            v = v*t.numerator+c*scale
        if (-1)**j*v <= 0:
            return False
    return g[0]>0 and g[-1]>0

def pts(F):
    while F:
        x = F & -F
        yield x
        F ^= x

def verify(n,A,B,LA,LB):
    E = (1<<n)-1
    z = A&B
    assert z.bit_count() <= 1
    lines = LA+LB
    join = {}
    for L in lines:
        for i,j in combinations(pts(L),2):
            assert (i|j) not in join
            join[i|j] = L
    planes = {A,B}
    for side,other,ls in ((A,B,LA),(B,A,LB)):
        for L in ls:
            for y in pts(E ^ side):
                F = L|y
                if L&z and y&other:
                    F |= join.get(z|y,z|y)
                planes.add(F)

    # For every line in every explicit plane verify closure, and disjointness
    # of the off-line points over all planes on that line. This checks unique
    # ownership of every covered independent triple without sampling triples.
    covered = Counter()
    residual = comb(n,3)-sum(comb(L.bit_count(),3) for L in lines)
    N = Counter()
    for P in planes:
        p = P.bit_count()
        assert 3 <= p <= n-2
        inside = {join.get(i|j,i|j) for i,j in combinations(pts(P),2)}
        col = 0
        for L in inside:
            assert L&P == L
            o = P^L
            assert not (covered[L]&o)
            covered[L] |= o
            l = L.bit_count()
            N[l,p] += 1
            col += comb(l,3)
        assert col < comb(p,3)
        residual -= comb(p,3)-col
    assert all(covered[L] == E^L for L in lines)
    # Each remaining independent triple has only ordinary pairs. Taking it
    # as a 3-point plane completes a rank-four erection. No (n-1)-point plane.
    assert residual >= 0
    N[2,3] += 3*residual
    return tuple(sorted((l,p,k) for (l,p),k in N.items() if k))

def variants(points,lens,overlap):
    if not lens:
        return {(): ()}
    ans = {}
    for pencil in (False,True):
        seq = []
        at = int(pencil)
        for l in lens:
            seq.append(([0] if pencil else [])+list(range(at,at+l-int(pencil))))
            at += l-int(pencil)
        if at > len(points) or max(lens)>=len(points):
            continue
        for anchor in ({0,1,len(points)-1} if overlap else {0}):
            labels = list(points)
            labels[0],labels[anchor] = labels[anchor],labels[0]
            ls = tuple(sum(1<<labels[k] for k in block) for block in seq)
            key = tuple(sorted((L.bit_count(),bool(overlap and L&1)) for L in ls))
            ans.setdefault(key,ls)
    return ans

tables = {}
for n in range(14,31):
    tables[n] = tab = compile_transform(n)
    uniform = decode(n,tab,((2,3,3*comb(n,3)),))
    assert uniform[0] == comb(n-1,4)
    common = separators(uniform)
    assert separates(uniform,common)
    found, allg = {}, set()
    tested = Counter()
    misses = 0
    examples = {}
    for t in (0,1):
        total = n+t
        for p in sorted({(total+1)//2, (total+1)//2+1, total-max(5,total//3)}):
            q = total-p
            apts = tuple(range(p))
            bpts = ((0,) if t else ())+tuple(range(p,n))
            A,B = (sum(1<<i for i in apts),sum(1<<i for i in bpts))
            used = set()
            @cache
            def side(which,lens):
                return variants(apts if which==0 else bpts,lens,t)
            for m in range(3,p):
                words = {(m,3),(m,m),(m,max(3,m//2+1)),(m,m,3),(m,3,3),(m,m,m,m)}
                for word in sorted(words | {w[::-1] for w in words}):
                    for k in range(len(word)+1):
                        for ka,LA in side(0,word[:k]).items():
                            for kb,LB in side(1,word[k:]).items():
                                if (ka,kb) in used:
                                    continue
                                used.add((ka,kb))
                                sig = verify(n,A,B,LA,LB)
                                tested[t] += 1
                                if sig not in found:
                                    g = decode(n,tab,sig)
                                    found[sig] = g
                                    allg.add(g)
                                    if not separates(g,common):
                                        misses += 1
                                        if not separates(g,separators(g)):
                                            y = sp.Symbol("y")
                                            P = sp.Poly.from_list(list(g[::-1]),y).sqf_part()
                                            neg = P.count_roots(-sp.oo,0)
                                            if neg != P.degree():
                                                print("SUSPECT",n,p,q,t,LA,LB,sig,g,
                                                      "sqfree degree/negative",P.degree(),neg,flush=True)
                                                raise SystemExit
                                if n==14 and p==8 and not t and sorted(word)==[3,3] and k in (1,2):
                                    examples[k] = (LA,LB,found[sig])
            side.cache_clear()
    print("n",n,"verified t=0,1",tested[0],tested[1],"N",len(found),
          "Gamma",len(allg),"degrees",dict(Counter(len(g)-1 for g in allg)),
          "outside uniform separator",misses,"seconds",round(time.monotonic()-start,1),flush=True)
    if n==14:
        print("n14 cuts from zero toward -infinity",tuple(map(str,common)),
              "matched examples: line bitmasks, ascending Gamma",examples,flush=True)

with tempfile.NamedTemporaryFile(prefix="rank4weights-",suffix=".pickle",delete=False) as f:
    pickle.dump(tables,f)
    print("exact transform cache",f.name,"bytes",f.tell(),flush=True)
```
