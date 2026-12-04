```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, gcd, prod
from fractions import Fraction

G = list(product(range(3), repeat=3))
X = range(9)
# The omitted two orbits are the reversals of these two.
O = [
    [(3*x+y, 3*x+(y+1)%3) for x,y in product(range(3), repeat=2)],
    [(3*x+y, 3*((x+1)%3)+z) for x,y,z in product(range(3), repeat=3)]
]

def cycles(items, action):
    left = set(items)
    out = []
    while left:
        u = min(left)
        C = []
        while u in left:
            left.remove(u)
            C.append(u)
            u = action(u)
        out.append(C)
    return out

def submasks(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask

def signature(g):
    a,b,c = g
    perm = [3*((i//3+a)%3)+(i%3+b*(i//3)+c)%3 for i in X]
    V = cycles(X, lambda i: perm[i])
    r = len(V)
    loc = {i:j for j,C in enumerate(V) for i in C}
    sizes = [len(C) for C in V]
    edges = []
    fixed = []
    for kind, orb in enumerate(O):
        EC = cycles(orb, lambda e: (perm[e[0]],perm[e[1]]))
        fixed.append(sum(len(C)==1 for C in EC))
        for C in EC:
            u,v = map(loc.get, C[0])
            L = len(C)
            if u != v:
                # Base-9 fields: vertical degree, transverse degree, #selected 1-cycles.
                key = (1 if kind==0 else 9) + 81*(L==1)
                edges.append((1<<u,1<<v,key,L))
    full = (1<<r)-1
    tree, component = {}, {}
    for S in range(1,full+1):
        m = S.bit_count()
        if m==1:
            tree[S] = component[S] = {0:1}
            continue
        p = defaultdict(int)
        # Mark and delete one tree edge. Each tree occurs exactly m-1 times.
        root = S & -S
        for B in submasks(S ^ root):
            A = S ^ B
            if not tree[A] or not tree[B]:
                continue
            cut = defaultdict(int)
            for u,v,key,L in edges:
                if ((A&u) and (B&v)) or ((A&v) and (B&u)):
                    cut[key] += L
            for key,w in cut.items():
                for ka,wa in tree[A].items():
                    for kb,wb in tree[B].items():
                        p[key+ka+kb] += w*wa*wb
        assert all(w%(m-1)==0 for w in p.values())
        tree[S] = {k:w//(m-1) for k,w in p.items()}
        ls = [l for j,l in enumerate(sizes) if S>>j&1]
        # Saturated-span index of a tree = prod(edge L)*gcd(vertex l)/prod(vertex l).
        num,den = gcd(*ls),prod(ls)
        assert all(w*num%den==0 for w in tree[S].values())
        component[S] = {k:w*num//den for k,w in tree[S].items()}
    forest = {0:{0:1}}
    for S in range(1,full+1):
        root = S & -S
        p = defaultdict(int)
        for A in submasks(S):
            if A&root:
                for ka,wa in component[A].items():
                    for kb,wb in forest[S^A].items():
                        p[ka+kb] += wa*wb
        forest[S] = dict(p)
    return (sizes.count(3), *fixed, tuple(sorted(forest[full].items())))

groups = defaultdict(list)
for g in G:
    groups[signature(g)].append(g)
sigs = list(groups)
print("Trace types (representative, population, X triples, fixed vertical/transverse edges):",
      [(groups[s][0],len(groups[s]),s[:3]) for s in sigs])
assert sum(map(len,groups.values())) == 27
# At identity, the two orbit colors together form the simple complete graph K9.
id_sig = next(s for s in sigs if (0,0,0) in groups[s])
assert sum(w for k,w in id_sig[3] if k%9+(k//9)%9==8) == 9**7

@lru_cache(None)
def kernel(A,B,D,shift):
    p = [1]
    for n,terms in [(A,((1,1),(2,1))), (B,((3,1),(6,1))), (D,((3,-1),))]:
        for _ in range(n):
            new = p + [0]*terms[-1][0]
            for j,w in terms:
                for k,v in enumerate(p):
                    new[k+j] += w*v
            p = new
    return (0,)*shift + tuple(p)

def addto(out,key,vec,w):
    if not w:
        return
    if key not in out:
        out[key] = [w*z for z in vec]
    else:
        dst = out[key]
        for k,z in enumerate(vec):
            dst[k] += w*z

def trace(s,i,j,T):
    x3,fv,fh,forest = s
    e1 = i*fv+j*fh
    e3 = (9*i+27*j-e1)//3
    r = 9-2*x3
    out = {}
    for key,w in forest:
        v,c,f = key%9,(key//9)%9,key//81
        if not i and v:
            continue
        h = v+c
        vec = kernel(e1+f,e3+x3,r-1-h,3*h-2*f)
        assert len(vec)==T+1
        addto(out,(v,c),vec,w)
    return out

chars = list(product(range(3),repeat=2))
# Twice the real part of each conjugate character; inverse elements have identical traces.
W = {ch:tuple(sum(2 if (ch[0]*a+ch[1]*b)%3==0 else -1 for a,b,c in groups[s])
                  for s in sigs) for ch in chars}
print("Linear character numerator weights (denominator 54):", W)

for i,j in product(range(3),(1,2)):
    E = 9*i+27*j
    T = 2*E+24
    traces = [trace(s,i,j,T) for s in sigs]
    polynomials = {}
    for weights in set(W.values()):
        raw = {}
        for w,tr in zip(weights,traces):
            for key,vec in tr.items():
                addto(raw,key,vec,w)
        shifted = {}
        # Total lengths are i+U and j+V, where U,V sum the individual length excesses.
        for (v,c),vec in raw.items():
            for n in range(v+1):
                for m in range(c+1):
                    addto(shifted,(n,m),vec,comb(v,n)*i**(v-n)*comb(c,m)*j**(c-m))
        assert all(z%54==0 for z in shifted[0,0])
        polynomials[weights] = shifted
    neg = pos = 0
    worst = None
    least = None
    for ch in chars:
        shifted = polynomials[W[ch]]
        z = min(shifted[0,0][4:T-2])//54
        least = z if least is None else min(least,z)
        for mon,vec in shifted.items():
            pos += sum(x>0 for x in vec)
            neg += sum(x<0 for x in vec)
            z = min(vec)
            if z<0 and (worst is None or z<worst[0]):
                worst = (z,ch,mon,vec.index(z))
    print("orbit counts, labeled unions, top bound, positive/negative shifted coefficients,",
          "least unit multiplicity for 4<=k<=top-3, worst negative numerator:",
          (i,j),comb(2,i)*comb(2,j),T,pos,neg,least,worst,flush=True)
    if i==j==1:
        def at(tr,k):
            return sum(vec[k]*2**v*3**c for (v,c),vec in tr.items())
        t4 = [at(tr,4) for tr in traces]
        f1 = [at(tr,1) for tr in traces]
        f4 = [z+(s[1]+s[2]+9-3*s[0]-1)*f for z,s,f in zip(t4,sigs,f1)]
        print("Positive vertical and transverse orbits, lengths (2,3):",
              "F(1)",f1,"F(4)",f4,"T(4)",t4,
              "q^4 linear multiplicities",
              {ch:Fraction(sum(w*z for w,z in zip(W[ch],t4)),54) for ch in chars})
```
