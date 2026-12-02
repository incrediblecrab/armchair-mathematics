```python
from itertools import permutations, product
from math import comb, factorial, gcd
from collections import Counter, defaultdict
import sympy as sp

# Exhaust the corank-five case with three triangles that meet pairwise
# in three DISTINCT elements. Their three binary row words are independent
# by odd parity. In the quotient by their common kernel, the six nonzero
# projected columns are the edges 01,02,03,12,13,23 of K4. All other
# nonzero columns are copies of the three directions in the 2D kernel.
K = 24                    # total multiplicity inside the common kernel
edges = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
vertex = [0,4,8,16]
low_perms = [(0,)+s for s in permutations((1,2,3))]

def canonical(twist):
    L = dict(zip(edges, (0,0,0)+twist))
    best = twist
    for p in permutations(range(4)):
        a,b,c,d,e,f = [L[tuple(sorted((p[u],p[v])))] for u,v in edges]
        z = (a^b^d, a^c^e, b^c^f)
        for h in low_perms:
            best = min(best, tuple(h[x] for x in z))
    return best

orbits = Counter(canonical(t) for t in product(range(4), repeat=3))
print("Normalized lift triples and orbit sizes:", sorted(orbits.items()), flush=True)

def rank(vs):
    piv = {}
    for v in vs:
        while v and v.bit_length() in piv:
            v ^= piv[v.bit_length()]
        if v:
            piv[v.bit_length()] = v
    return len(piv)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [x//g for x in a]

def sturm(g):
    a = prim(list(g))
    seq = [a]
    if len(a)>1:
        seq.append(prim([i*a[i] for i in range(1,len(a))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            d = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*x for x in a]
            for i,v in enumerate(b):
                a[d+i] -= c*v
            a = prim(a)
        if not a:
            t = sp.Symbol("t")
            sf = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sf.all_coeffs()))))
        seq.append([-x for x in a])
    def variations(xs):
        s = [x>0 for x in xs if x]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return len(seq[0])-1, variations((-1)**(len(p)-1)*p[-1] for p in seq), variations(p[0] for p in seq)

N = K+6
w = N+factorial(N).bit_length()+1
B = 1<<w
maskB = B-1
pw = [1<<(w*i) for i in range(N+1)]
binoms = [[comb(i,j) for j in range(i)] for i in range(K+1)]
def unpack(z,r):
    h = [(z>>(i*w))&maskB for i in range(r)]
    assert z>>(r*w)==0 and h==h[::-1] and h[0]>0
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    assert min(g)>=0
    while g[-1]==0:
        g.pop()
    return tuple(g)

def bits(s):
    return [i for i in range(6) if (s>>i)&1]

stats = Counter()
rootcache = {}
# Look for a common rational separator certificate as well as doing Sturm.
exps = list(range(6,-33,-1))
byrank = {}
def signs_at_powers(g):
    pos = neg = 0
    for j,e in enumerate(exps):
        if e>=0:
            x = -(1<<e)
            y = 0
            for c in reversed(g):
                y = y*x+c
        else:
            y = g[-1]
            for h,c in enumerate(reversed(g[:-1]),1):
                y = (c<<(-e*h))-y
        pos |= (y>0)<<j
        neg |= (y<0)<<j
    return pos,neg

def run(twist):
    lifted = [(vertex[i]^vertex[j])|k for (i,j),k in zip(edges,(0,0,0)+twist)]
    shell = {s:[lifted[i] for i in bits(s)] for s in range(64)}
    ranks = [[rank(shell[s]+[v for i,v in enumerate((1,2,3)) if u>>i&1])
              for s in range(64)] for u in range(8)]
    proj = [rank([x>>2 for x in shell[s]]) for s in range(64)]
    masks = [s for s in range(64)
             if all(proj[s]==proj[s^(1<<i)] for i in bits(s))]
    proper = [[j for j,t in enumerate(masks[:h]) if t&s==t] for h,s in enumerate(masks)]
    shell_ok = [[all(ranks[u][s]==ranks[u][s^(1<<i)] for i in bits(s))
                 for s in masks] for u in range(8)]
    # Whitney subset formula: |mu(M)| = sum_{I independent in N} (-1)^(5-|I|).
    whitney = []
    for u in range(8):
        whitney.append(sum((-1)**(5-ranks[u][s]) for s in range(64)
                           if ranks[u][s]==u.bit_count()+s.bit_count()))
    P = [{},{},{}]
    counts = Counter()
    seen = set()
    for i in range(K+1):
        for j in range(K+1-i):
            for k in range(K+1-i-j):
                b = (i,j,k)
                u = sum(1<<d for d,n in enumerate(b) if n)
                single = [1<<d for d,n in enumerate(b) if n==1]
                # Partial binomial transforms, in shell, i, j, k order.
                # Each axis increment uses only already finalized entries.
                lo = []
                for d,n in enumerate(b):
                    v0,v1 = [0]*len(masks),[0]*len(masks)
                    for m,c in enumerate(binoms[n]):
                        src0,src1 = P[d][b[:d]+(m,)+b[d+1:]]
                        v0 = [x+c*y for x,y in zip(v0,src0)]
                        v1 = [x+c*y for x,y in zip(v1,src1)]
                    lo.append((v0,v1))
                raw0,raw1 = [],[]
                sh0,sh1 = [],[]
                for h,s in enumerate(masks):
                    r = i+j+k+s.bit_count()-ranks[u][s]
                    a = sum(raw0[t] for t in proper[h])
                    v = sum(raw1[t] for t in proper[h])
                    cyclic = shell_ok[u][h] and all(ranks[u^bit][s]==ranks[u][s] for bit in single)
                    f = 0
                    if cyclic:
                        if r==0:
                            assert not (i or j or k or s)
                            f = 1
                        else:
                            # f(a)=(-1)^nu(a) H(a;B).
                            # The two sums store f(a) and B^(N-nu(a))*f(a).
                            z0 = a+sum(x[h] for x,_ in lo)
                            z1 = v+sum(y[h] for _,y in lo)
                            num = z0-((z1>>((N-r)*w))<<w)
                            inc,rem = divmod(num,B-1)
                            assert rem==0
                            f = pw[r]+inc
                        if s==63 and r>=9 and ranks[u][s]==5:
                            g = unpack((-1)**r*f,r)
                            mob = sum(c*(i if t&1 else 1)*(j if t&2 else 1)*(k if t&4 else 1)
                                      for t,c in enumerate(whitney))
                            assert mob==g[0]
                            key = (r,g)
                            if key not in rootcache:
                                d,vm,v0 = sturm(g)
                                if vm-v0!=d:
                                    print("DEFICIT: columns", [1,2,3]+lifted, "multiplicities",
                                          list(b)+[1]*6,"rank",r,"gamma",g,"Sturm",(d,vm,v0),flush=True)
                                    return False
                                rootcache[key] = (d,vm,v0)
                                pos,neg = signs_at_powers(g)
                                if r in byrank:
                                    p,n = byrank[r]
                                    pos,neg = p&pos,n&neg
                                byrank[r] = pos,neg
                            counts[r] += 1
                            stats[(r,len(g)-1,*rootcache[key])] += 1
                            seen.add(key)
                            if twist==max(orbits) and b==(9,8,7):
                                print("Rank-25 example:",lifted,b,g,rootcache[key],flush=True)
                    vscaled = f<<((N-r)*w)
                    raw0.append(f)
                    raw1.append(vscaled)
                    sh0.append(a+f)
                    sh1.append(v+vscaled)
                for d in range(3):
                    P[d][b] = (sh0,sh1)
                    if d<2:
                        sh0 = [x+y for x,y in zip(sh0,lo[d][0])]
                        sh1 = [x+y for x,y in zip(sh1,lo[d][1])]
    print("twist",twist,"lifted",lifted,"tested",sum(counts.values()),
          "distinct (rank,gamma)",len(seen),flush=True)
    return True

for twist in sorted(orbits):
    if not run(twist):
        break
else:
    print("rank, original gamma degree, square-free degree, V(-inf), V(0), count:")
    print(sorted(stats.items()))
    print("distinct (rank,gamma) across lifts:",len(rootcache))
    for r,(pos,neg) in sorted(byrank.items()):
        d = (r-1)//2
        out = []
        start = 0
        for j in range(1,d):
            cand = neg if (d-j)%2 else pos
            h = next((h for h in range(start,len(exps)) if cand>>h&1),None)
            if h is None:
                break
            out.append(exps[h])
            start = h+1
        print("rank",r,"common separators -2^e, exponents:",
              out if len(out)==d-1 else "grid insufficient")
```
