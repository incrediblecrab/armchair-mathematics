```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, factorial, lcm
import sympy as sp

# Combine the two balanced wings with the 34 edge. Normalize the tree
# 13,24,34 to gain 1; take all F11* on 12 and arbitrary NONEMPTY subsets
# of F11* on each of 23 and 14. Store inverse gains on 14 as the labels B.
p = 11
labels = range(1, p)
edges = ([(0,1,g) for g in labels] + [(1,2,g) for g in labels]
         + [(0,3,pow(g,-1,p)) for g in labels] + [(0,2,1),(1,3,1),(2,3,1)])
full = (1 << len(edges)) - 1
fixed = 1023 | (7 << 30)
planes = []
for i in range(4):
    for tail in product(range(p), repeat=3-i):
        y = (0,)*i + (1,) + tail
        planes.append(sum(1 << j for j,(u,v,g) in enumerate(edges)
                          if (y[u]-g*y[v]) % p == 0))
assert len(planes) == 1464

rich = set()
for i,j in combinations(range(len(edges)),2):
    pair = (1<<i) | (1<<j)
    line = full
    for H in planes:
        if H & pair == pair:
            line &= H
    if line.bit_count() >= 3:
        rich.add(line)
inc = {L: [i for i,H in enumerate(planes) if H & L == L] for L in rich}
assert all(len(v) == p+1 for v in inc.values())

def flags(A,B):
    selected = fixed | (A << 10) | (B << 20)
    hs = [(selected & H).bit_count() for H in planes]
    # Start with ordered pairs in each plane. Replace the pairs on every
    # rich line by its point-line incidences. If h=k the plane has rank <3.
    c = Counter({(2,h): num*h*(h-1) for h,num in Counter(hs).items() if h>=3})
    for L,idx in inc.items():
        k = (selected & L).bit_count()
        if k >= 3:
            for i in idx:
                h = hs[i]
                c[2,h] -= k*(k-1)
                if h > k:
                    c[k,h] += k
    assert min(c.values()) >= 0
    return tuple(sorted((k,v) for k,v in c.items() if v))

def gamma(a):
    a = list(a)
    D = len(a)-1
    v = []
    for k in range(D//2+1):
        g = a[k]
        v.append(g)
        for j in range(D-2*k+1):
            a[k+j] -= g*comb(D-2*k,j)
    assert not any(a)
    return tuple(v)

@cache
def engine(n):
    r = n-4
    f = [factorial(i) for i in range(n+1)]
    B = 1 << (2*n + f[n].bit_length() + 3)
    nonlast = [(-1)**(d+1)*((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    last = [(-B)**d + nonlast[d] for d in range(r+1)]

    @cache
    def word(j,k):
        # The primal jumps are 1,2,j,k (simple primal). Average Q^{-1}R
        # on reversed, complemented rank words via flat inclusion-exclusion.
        w = [int(i not in (1,2,j,k)) for i in range(n,0,-1)]
        pref = [0]
        for x in w:
            pref.append(pref[-1]+x)
        val = [1]+[0]*n
        for a in range(n):
            h = 0
            while a+h<n and not w[a+h]:
                h += 1
            for b in range(a+h+1,n+1):
                d = pref[b]-pref[a]
                val[b] += (val[a]*comb(b,a)*(-1)**h*comb(b-a-1,h)
                           * (last if b==n else nonlast)[d])
        return val[n]

    @cache
    def flag_weight(b,c):
        mass = v = 0
        jumps = (b-1)*(c-b)*(n-c)
        for j in range(3,b+2):
            u = jumps * (f[b-2]//f[b-j+1])
            for k in range(j+1,c+2):
                count = u * (f[c-j]//f[c-k+1]) * f[n-k]
                mass += count
                v += count*word(j,k)
        return mass,v

    def solve(profile):
        mass = total = 0
        for (b,c),mult in profile:
            m,v = flag_weight(b,c)
            mass += mult*m
            total += mult*v
        assert mass == f[n]
        h,rem = divmod(total,f[n])
        assert rem == 0
        coeff = []
        for _ in range(r):
            a = (h+B//2)%B-B//2
            coeff.append(a)
            h = (h-a)//B
        assert h == 0
        return gamma(coeff)
    return solve

z = sp.Symbol("z")
def poly(v):
    return sp.Poly.from_list(v[::-1], gens=z, domain=sp.ZZ)

@cache
def euler_data(n):
    a = [1]
    for m in range(2,n-4):
        a = [(k+1)*(a[k] if k<len(a) else 0)+(m-k)*(a[k-1] if k else 0)
             for k in range(m)]
    E = poly(gamma(a))
    d = (n-5)//2
    bounds = []
    for (lo,hi),mult in reversed(E.intervals(eps=sp.Rational(1,10**40))):
        assert mult==1 and hi<0
        q = lcm(int(lo.q),int(hi.q))
        l,u = int(lo*q),int(hi*q)
        bounds.append(([q**(d-j)*(l if j%2 else u)**j for j in range(d+1)],
                       [q**(d-j)*(u if j%2 else l)**j for j in range(d+1)]))
    return E,bounds

def sg(x):
    return 1 if x>0 else -1 if x<0 else 0

def variations(s):
    s = [x for x in s if x]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(G):
    # Primitive integer Sturm sequence, rescaling each negative remainder
    # by a strictly positive rational. Restart on the square-free part if needed.
    a = G.primitive()[1]
    b = a.diff().primitive()[1]
    seq = [a,b]
    while b.degree()>0:
        t = a.prem(b)
        if t.is_zero:
            return sturm(G.exquo(b))
        if b.LC()>0 or (a.degree()-b.degree()+1)%2==0:
            t = -t
        a,b = b,t.primitive()[1]
        seq.append(b)
    return seq[0].degree(), (
        variations([sg(q.LC())*(-1)**q.degree() for q in seq]),
        variations([sg(q.nth(0)) for q in seq]),
        variations([sg(q.LC()) for q in seq]))

@cache
def certify(n,v):
    assert all(x>0 for x in v)
    G = poly(v)
    deg,V = sturm(G)
    E,bounds = euler_data(n)
    signs = []
    for lo,hi in bounds:
        if sum(a*b for a,b in zip(lo,v))>0:
            signs.append(1)
        elif sum(a*b for a,b in zip(hi,v))<0:
            signs.append(-1)
        else:
            signs,cur = [],1
            for _,mult in reversed(sp.polys.polytools.intervals([E,G])):
                if 0 in mult:
                    signs.append(0 if 1 in mult else cur)
                if mult.get(1,0)%2:
                    cur = -cur
            break
    return deg,V,tuple(signs)

# Completeness of the compression: in a plane normal with no zero
# coordinate set u=y2/y3, v=y4/y1, w=y4/y3 (1-based indices). Its active
# edges are 12 always; 23,14 iff u in A,v in B; 13,24,34 iff w=v,w=u,w=1.
# Hence a simultaneous permutation of the ten labels fixing 1 preserves
# every plane's selected support graph, up to permuting the planes. Its
# rich lines are exactly its triangles. With some zero coordinates, extend
# them first by artificial nonzero values, apply the same description on
# the nonzero vertices, then divide the count by 10^(number of zeros).
# The zero vertices form a disjoint block of at most three vertices: its
# coordinate-line sizes depend only on |A|,|B|; its balanced triangle
# counts are |A| (123), |B| (124), [1 in B] (134), [1 in A] (234).
# Thus only four Venn-cell sizes off 1 and two membership bits at 1 matter.
groups = defaultdict(list)
for common in range(10):
    for onlyA in range(10-common):
        for onlyB in range(10-common-onlyA):
            unused = 9-common-onlyA-onlyB
            shared = ((1<<common)-1)<<1
            A0 = shared | (((1<<onlyA)-1)<<(1+common))
            B0 = shared | (((1<<onlyB)-1)<<(1+common+onlyA))
            mult = factorial(9)//(factorial(common)*factorial(onlyA)
                                   *factorial(onlyB)*factorial(unused))
            for i,j in product((0,1),repeat=2):
                A,B = A0|i,B0|j
                if A and B:
                    groups[13+A.bit_count()+B.bit_count()].append((A,B,mult))

assert sum(m for rows in groups.values() for _,_,m in rows) == 1023**2
control = engine(15)(flags(1,1))
assert control == (192,261995,13801941,111022952,161055539,21811160)
print("F11 dense-12 / two variable wings / fixed 34: profiles, assignments",
      sum(map(len,groups.values())),1023**2,flush=True)
all_certs = Counter()
for n,rows in sorted(groups.items()):
    profiles,polys = {},set()
    certs = Counter()
    for A,B,mult in rows:
        key = flags(A,B)
        if key not in profiles:
            profiles[key] = engine(n)(key)
        v = profiles[key]
        polys.add(v)
        d,V,s = certify(n,v)
        deficit = d-(V[0]-V[1])
        alt = s == tuple((-1)**(j+1) for j in range(len(s)))
        certs[(d,V,alt)] += mult
        all_certs[(deficit,alt)] += mult
        if deficit:
            print("COUNTEREXAMPLE n,23 gains,14 gains,gamma,sqfree degree,V:",
                  n,[g for g in labels if A>>(g-1)&1],
                  [pow(g,-1,p) for g in labels if B>>(g-1)&1],v,d,V,flush=True)
            raise SystemExit
    assert sum(certs.values()) == comb(20,n-13)-2*(comb(10,n-13) if n-13<=10 else 0)
    print("n,Venn reps,distinct flag profiles,distinct gamma,mu range,certs:",
          n,len(rows),len(profiles),len(polys),(min(polys)[0],max(polys)[0]),
          dict(certs),flush=True)
    if n==33:
        print("Full two-wing endpoint gamma:",next(iter(polys)),flush=True)
print("All (Sturm deficit,Eulerian alternation):",dict(all_certs))
```
