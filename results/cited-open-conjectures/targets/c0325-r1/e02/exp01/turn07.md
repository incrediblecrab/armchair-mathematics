```python
from itertools import combinations, permutations, product
from collections import Counter

# Cover the remaining interpretation of "hexagon": six distinct projective
# vertices, but with collinear triples. A small generic perturbation preserves
# every nonzero point bracket, so degenerations of the four uniform types suffice.
P = list(combinations(range(6),3))
E = list(combinations(range(6),2))
T = list(combinations(range(15),3))
match = [t for t in T if len({v for i in t for v in E[i]})==6]
pi = {t:i for i,t in enumerate(P)}
ei = {t:i for i,t in enumerate(E)}
mi = {t:i for i,t in enumerate(match)}
def parity(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))
def mask(t):
    return sum(1<<i for i in t)
PM = list(map(mask,P))
EM = list(map(mask,E))
signs = list(product((-1,1),repeat=6))
flips = [sum(1<<i for i,(a,b,c) in enumerate(P) if s[a]*s[b]*s[c]<0) for s in signs]
def norm(p):
    S = sum(1<<i for i,x in enumerate(p) if x)
    A = sum(1<<i for i,x in enumerate(p) if x>0)
    return S,min(A^(f&S) for f in flips)
def unpack(k):
    S,A = k
    return tuple((1 if A>>i&1 else -1) if S>>i&1 else 0 for i in range(20))

types = ["+++++-----+---------","+++++-----+--------+",
         "+++++-----+-------++","+++++-----++----++++"]
big = [mask(t) for k in (3,4,5) for t in combinations(range(6),k)]
incidences = []
def flats(start,used,Z):
    if used:
        incidences.append(Z)
    for j in range(start,len(big)):
        f = big[j]
        if all((f&g).bit_count()<=1 for g in used):
            flats(j+1,used+[f],Z|sum(1<<i for i,g in enumerate(PM) if g&f==g))
flats(0,[],0)
pointrows = []
for a in range(6):
    for b,c,d,e in combinations([i for i in range(6) if i!=a],4):
        pointrows.append([(pi[tuple(sorted(t))],parity(t)) for t in
                          ((a,b,c),(a,d,e),(a,b,d),(a,c,e),(a,b,e),(a,c,d))])
def gp(v):
    x,y,z = v[0]*v[1],-v[2]*v[3],v[4]*v[5]
    return min(x,y,z)<0<max(x,y,z) or x==y==z==0
possible = set()
for ss in types:
    for Z in incidences:
        p = tuple(0 if Z>>i&1 else (1 if x=='+' else -1) for i,x in enumerate(ss))
        if all(gp([s*p[i] for i,s in row]) for row in pointrows):
            possible.add(norm(p))
actions = []
for perm in permutations(range(6)):
    tb = [tuple(perm[i] for i in t) for t in P]
    actions.append((perm,[(pi[tuple(sorted(t))],parity(t)) for t in tb]))
pointreps = []
while possible:
    p = unpack(min(possible))
    orbit = {norm(tuple(s*p[i] for i,s in act)) for perm,act in actions}
    possible -= orbit
    pointreps.append(p)
print("Degenerate point-type upper bound:",len(pointreps),flush=True)

def cross(p,q):
    a,b,c = p
    x,y,z = q
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def dot(p,q):
    return sum(a*b for a,b in zip(p,q))
basis = ((1,0,0),(0,1,0),(0,0,1))
coef = [[] for _ in match]
for x,y in product(basis,repeat=2):
    pts = (*basis,(1,1,1),x,y)
    H = [cross(pts[a],pts[b]) for a,b in E]
    for v,(i,j,k) in zip(coef,match):
        v.append(dot(cross(H[i],H[j]),H[k]))
look = {tuple(s*x for x in v):(i,s) for i,v in enumerate(coef) for s in (1,-1)}
pot = [[0]*9]+[[s*x for x in coef[i]] for i,s in ((0,1),(4,1),(8,1),(10,-1),(12,-1))]
diff = [look[tuple(x-y for x,y in zip(a,b))] for a,b in combinations(pot,2)]
vectors = set()
for k in range(1,7):
    for ranks in product(range(k),repeat=6):
        if len(set(ranks))==k:
            v = [0]*15
            for (i,s),(a,b) in zip(diff,E):
                v[i] = s*((ranks[a]>ranks[b])-(ranks[a]<ranks[b]))
            vectors.add(tuple(v))
assert len(vectors)==4683

def seedspec(p):
    def br(t):
        return parity(t)*p[pi[tuple(sorted(t))]] if len(set(t))==3 else 0
    F = [sum(1<<i for i in range(6) if not br((*e,i))) for e in E]
    ids = sorted({F.index(f) for f in F})
    tlist = list(combinations(ids,3))
    ch = []
    variables = []
    for t in tlist:
        for r in range(3):
            i,j,k = (t[(r+h)%3] for h in range(3))
            common = F[i]&F[j]
            if not common:
                continue
            assert common.bit_count()==1
            a = common.bit_length()-1
            b = next(v for v in E[i] if v!=a)
            c = next(v for v in E[j] if v!=a)
            z = next(v for v in range(6) if not F[i]>>v&1)
            w = next(v for v in range(6) if not F[j]>>v&1)
            # Convert the chosen oriented chords into a cross b and a cross c.
            scale = br((*E[i],z))*br((a,b,z))*br((*E[j],w))*br((a,c,w))
            ch.append(scale*br((a,b,c))*br((*E[k],a)))
            break
        else:
            assert all(F[i]==EM[i] for i in t)
            variables.append(t)
            ch.append(None)
    ix = {t:i for i,t in enumerate(tlist)}
    var = {ix[t]:i for i,t in enumerate(variables)}
    C = {}
    for a in ids:
        for b,c,d,e in combinations([x for x in ids if x!=a],4):
            ts = ((a,b,c),(a,d,e),(a,b,d),(a,c,e),(a,b,e),(a,c,d))
            row = [(ix[tuple(sorted(t))],parity(t)) for t in ts]
            keys = tuple(sorted({var[i] for i,s in row if i in var}))
            if not keys:
                if not gp([s*ch[i] for i,s in row]):
                    return ids,variables,set()
                continue
            if keys not in C:
                C[keys] = set(product((-1,0,1),repeat=len(keys)))
            good = set()
            for v in C[keys]:
                m = dict(zip(keys,v))
                if gp([s*(m[var[i]] if i in var else ch[i]) for i,s in row]):
                    good.add(v)
            C[keys] = good
    vs = {tuple(v[mi[t]] for t in variables) for v in vectors}
    return ids,variables,{v for v in vs if all(tuple(v[i] for i in k) in S for k,S in C.items())}

total = 0
for p in pointreps:
    ids,variables,vs = seedspec(p)
    vi = {t:i for i,t in enumerate(variables)}
    acts = set()
    for perm,act in actions:
        pp = tuple(s*p[i] for i,s in act)
        if norm(p)!=norm(pp):
            continue
        ep = [tuple(perm[i] for i in e) for e in E]
        es = [ei[tuple(sorted(e))] for e in ep]
        for sg in signs:
            if any(pp[i]*sg[a]*sg[b]*sg[c]!=p[i] for i,(a,b,c) in enumerate(P)):
                continue
            re = (-1)**sum(s<0 for s in sg)
            tr = []
            for t in variables:
                h = tuple(es[i] for i in t)
                a,b,c = t
                tr.append((vi[tuple(sorted(h))],re*parity(h)*parity(ep[a])*parity(ep[b])*parity(ep[c])))
            acts.add(tuple(tr))
    reps = []
    while vs:
        v = min(vs)
        orb = {tuple(s*v[i] for i,s in tr) for tr in acts}
        assert orb<=vs
        vs -= orb
        reps.append(sum((x+1)*3**i for i,x in enumerate(v)))
    total += len(reps)
    print("".join({-1:"-",0:"0",1:"+"}[x] for x in p),
          "distinct chords",len(ids),"undetermined triples",len(variables),"codes",reps,flush=True)
print("Total degenerate representatives:",total)
```
