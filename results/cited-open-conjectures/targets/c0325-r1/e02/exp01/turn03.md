```python
from itertools import combinations, product
from collections import Counter
from math import isqrt
from hashlib import sha256

# Cover every strictly convex hexagon, without choosing numerical coordinates.
# With counterclockwise labels all increasing point brackets have sign +1.
def parity(t):
    return (-1)**sum(x > y for x,y in combinations(t,2))

def bracket(t):
    return parity(t) if len(set(t)) == 3 else 0

edges = list(combinations(range(6),2))
triples = list(combinations(range(15),3))
ix = {t:i for i,t in enumerate(triples)}
full = (1<<15)-1

def bits(m):
    while m:
        v = m & -m
        yield v
        m ^= v

def chord_det(t):
    for k in range(3):
        e,f,g = (edges[t[(k+r)%3]] for r in range(3))
        shared = set(e)&set(f)
        if shared:
            a = shared.pop()
            b, = set(e)-{a}
            c, = set(f)-{a}
            return ((1 if e[0]==a else -1)*(1 if f[0]==a else -1)
                    * bracket((a,b,c))*bracket((*g,a)))
    return None

template = [chord_det(t) for t in triples]
unknown = [i for i,v in enumerate(template) if v is None]
assert len(unknown)==15
constraints = {}
def term(a,b,c):
    t = (a,b,c)
    return ix[tuple(sorted(t))],parity(t)

for a in range(15):
    for b,c,d,e in combinations([i for i in range(15) if i!=a],4):
        row = [term(*t) for t in ((a,b,c),(a,d,e),(a,b,d),(a,c,e),(a,b,e),(a,c,d))]
        keys = tuple(sorted({i for i,s in row if template[i] is None}))
        if keys not in constraints:
            constraints[keys] = set(product((-1,0,1),repeat=len(keys)))
        good = set()
        for vals in constraints[keys]:
            m = dict(zip(keys,vals))
            v = [s*m.get(i,template[i]) for i,s in row]
            w = (v[0]*v[1],-v[2]*v[3],v[4]*v[5])
            if min(w)<0<max(w) or w==(0,0,0):
                good.add(vals)
        assert good
        constraints[keys] = good

domains = [sorted(v[0] for v in constraints.get((i,),{(-1,),(0,),(1,)})) for i in unknown]
allch = set()
for x in product(*domains):
    m = dict(zip(unknown,x))
    if all(tuple(m[i] for i in k) in vs for k,vs in constraints.items()):
        allch.add(tuple(m.get(i,v) for i,v in enumerate(template)))
print("Convex hexagon: sign completions by matching concurrencies:",
      sorted(Counter(sum(ch[i]==0 for i in unknown) for ch in allch).items()),flush=True)

# Deduplicate only by actual relabellings of the six vertices; keep all
# nonisomorphic sign patterns, not just distinct intersection lattices.
actions = []
for k,s in product(range(6),(1,-1)):
    p = [(k+s*i)%6 for i in range(6)]
    E = [tuple(p[i] for i in e) for e in edges]
    em = [edges.index(tuple(sorted(e))) for e in E]
    act = []
    for t in triples:
        st = tuple(em[i] for i in t)
        a,b,c = t
        act.append((ix[tuple(sorted(st))],parity(st)*parity(E[a])*parity(E[b])*parity(E[c])))
    actions.append(act)
unseen = set(allch)
reps = []
while unseen:
    ch = min(unseen)
    orb = {tuple(s*ch[i] for i,s in act) for act in actions}
    assert orb<=unseen
    reps.append((ch,len(orb)))
    unseen-=orb
print("Dihedral representatives:",len(reps),flush=True)

def geometry(ch):
    def det(i,j,k):
        if i==k or j==k or i==j:
            return 0
        t = i,j,k
        return parity(t)*ch[ix[tuple(sorted(t))]]
    flats, chambers = set(),set()
    for i,j in combinations(range(15),2):
        v = [det(i,j,k) for k in range(15)]
        L = sum(1<<k for k,z in enumerate(v) if not z)
        if L in flats:
            continue
        flats.add(L)
        w = next(k for k in range(15) if v[k])
        fixed = sum(1<<k for k in range(15) if v[k]>0)
        for h in bits(L):
            k = h.bit_length()-1
            # At the ray h_i cross h_j, move along plane k in either
            # direction, then choose either side of k.
            pos = sum(1<<l for l in range(15) if not v[l] and det(k,l,w)*v[w]>0)
            for A in (pos,L^h^pos):
                t = fixed|A
                chambers.update((t,t|h,full^t,full^(t|h)))
    assert len(chambers)==2+2*sum(f.bit_count()-1 for f in flats)
    return tuple(sorted(flats)),tuple(sorted(chambers))

def partition(M,u,lines,a,b):
    adj = {v:[] for v in bits(M^u)}
    long = []
    for f in lines:
        if f&u:
            v,*others = bits(f^u)
            p = 0
        elif f.bit_count()==2:
            v,*others = bits(f)
            p = 1
        else:
            long.append(f)
            continue
        for w in others:
            adj[v].append((w,p))
            adj[w].append((v,p))
    colors, parts = {},[]
    for root in adj:
        if root in colors:
            continue
        stack = [root]
        colors[root] = 0
        pair = [0,0]
        while stack:
            v = stack.pop()
            c = colors[v]
            pair[c] |= v
            for w,p in adj[v]:
                k = c^p
                if w not in colors:
                    colors[w] = k
                    stack.append(w)
                elif colors[w]!=k:
                    return None
        parts.append(pair)
    for flips in product((0,1),repeat=len(parts)-1):
        R = sum(pair[e] for pair,e in zip(parts,(0,)+flips))
        if R.bit_count() in (a,b) and all((f&R).bit_count() in (1,f.bit_count()-1) for f in long):
            return R,M^u^R
    return None

def nice_seeds(flats):
    out = []
    for n in range(8,13):
        for E in combinations(range(15),n):
            M = sum(1<<i for i in E)
            lines = [g for f in flats if (g:=f&M).bit_count()>=2]
            s = sum(f.bit_count()-1 for f in lines)
            D = (n-1)**2-4*(s-n+1)
            if D<0 or isqrt(D)**2!=D:
                continue
            a = (n-1-isqrt(D))//2
            b = n-1-a
            if a<=0:
                continue
            choices = [(u,pi) for u in bits(M) if (pi:=partition(M,u,lines,a,b))]
            if choices:
                Q = tuple(1+min(k,a,b,n-1-k) for k in range(n))
                out.append((M,Q,choices))
    return out

def lattice(T):
    T.sort(key=lambda t:(t.bit_count(),t))
    up = [sum(1<<j for j,y in enumerate(T) if x&y==x) for x in T]
    for i,A in enumerate(up):
        for D in up[:i]:
            C = A&D
            k = (C&-C).bit_length()-1
            if C!=up[k]:
                return False
    return True

cache = {}
census = Counter()
failed = []
for num,(ch,weight) in enumerate(reps,1):
    flats,chambers = geometry(ch)
    if flats not in cache:
        cache[flats] = nice_seeds(flats)
    seeds = cache[flats]
    choices = passed = 0
    digest = sha256()
    for M,Q,opts in seeds:
        topes = sorted({x&M for x in chambers})
        assert len(topes)==2*sum(Q)
        known = {}
        for u,pi in opts:
            choices += 1
            side = [x for x in topes if not x&u]
            for B in side:
                h = [0]*len(Q)
                for x in side:
                    h[(x^B).bit_count()]+=1
                if tuple(h)!=Q:
                    continue
                key = min(B,B^M)
                if key not in known:
                    known[key] = lattice([x^B for x in topes])
                if known[key]:
                    passed += 1
                    digest.update(f"{M},{u},{B};".encode())
                    break
            else:
                failed.append((num,M,u,pi))
    census[len(seeds),choices,passed]+=weight
    print("orbit",num,"size",weight,"matching signs",
          ''.join({-1:'-',0:'0',1:'+'}[ch[i]] for i in unknown),
          "nice seeds/choices/passes",len(seeds),choices,passed,
          "witness digest",digest.hexdigest()[:16],flush=True)

print("Censuses (seeds,choices,passes): number of sign patterns:",sorted(census.items()))
print("Pairs of convex censuses matching the logged totals:",
      [(p,q) for p in sorted(census) for q in sorted(census)
       if p<=q and (p[0]+q[0],p[1]+q[1])==(780,4368)])
print("Failed representative choices:",len(failed),failed[:10])
```
