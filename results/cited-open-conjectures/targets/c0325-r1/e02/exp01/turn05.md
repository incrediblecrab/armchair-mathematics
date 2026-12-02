```python
from itertools import combinations, product
from collections import Counter
from math import comb, isqrt
from hashlib import sha256

# Representatives from the exact projective-type and matching-sign enumeration
# in turns 2 and 4. Decode matching signs in lexicographic chord-triple order.
types = [
    ("+++++-----+---------", [(18144,6),(18873,6),(19602,6),(4802571,6),(4801851,2),(18145,6),(18874,3),(4802572,3),(4801852,1)]),
    ("+++++-----+--------+", [(19440,4),(4802409,4),(4802490,1)]),
    ("+++++-----+-------++", [(19440,12),(4802409,6),(19521,6),(4802490,3),(19467,6),(19548,3),(4802439,2),(4802520,1)]),
    ("+++++-----++----++++", [(13858782,60),(13860969,60),(11166585,60),(12760908,60),(10103703,60),(11698026,30),(12780591,60),(13312032,30),(11173146,30),(13841313,20),(10110291,20),(11704614,10),(12404481,20),(12411042,10),(12424146,5),(10287528,5),(11899348,1)])
]
E = list(combinations(range(6),2))
P = list(combinations(range(6),3))
T = list(combinations(range(15),3))
FULL = (1<<15)-1

def bits(m):
    while m:
        v = m & -m
        yield v
        m ^= v

def parity(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))

def geometry(ss,code):
    p = {t:1 if s=='+' else -1 for t,s in zip(P,ss)}
    def bracket(t):
        return parity(t)*p[tuple(sorted(t))] if len(set(t))==3 else 0
    d = [[[0]*15 for _ in E] for _ in E]
    for t in T:
        for r in range(3):
            e,f,g = (E[t[(r+k)%3]] for k in range(3))
            common = set(e)&set(f)
            if common:
                a, = common
                b, = set(e)-common
                c, = set(f)-common
                v = parity((a,b))*parity((a,c))*bracket((a,b,c))*bracket((*g,a))
                break
        else:
            v = code%3-1
            code //= 3
        i,j,k = t
        d[i][j][k]=d[j][k][i]=d[k][i][j]=v
        d[j][i][k]=d[k][j][i]=d[i][k][j]=-v
    assert code==0
    F, C = set(),set()
    for i,j in combinations(range(15),2):
        v = d[i][j]
        L = sum(1<<k for k,z in enumerate(v) if not z)
        if L in F:
            continue
        F.add(L)
        w = next(k for k in range(15) if v[k])
        fixed = sum(1<<k for k,z in enumerate(v) if z>0)
        for h in bits(L):
            k = h.bit_length()-1
            pos = sum(1<<l for l in range(15) if not v[l] and d[k][l][w]*v[w]>0)
            for A in (pos,L^h^pos):
                t = fixed|A
                C.update((t,t|h,FULL^t,FULL^(t|h)))
    assert len(C)==2+2*sum(f.bit_count()-1 for f in F)
    return tuple(sorted(F)),tuple(sorted(C))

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
    color,components = {},[]
    for root in adj:
        if root in color:
            continue
        stack = [root]
        color[root] = 0
        pair = [0,0]
        while stack:
            v = stack.pop()
            c = color[v]
            pair[c] |= v
            for w,h in adj[v]:
                k = c^h
                if w not in color:
                    color[w] = k
                    stack.append(w)
                elif color[w]!=k:
                    return None
        components.append(pair)
    for flip in product((0,1),repeat=len(components)-1):
        R = sum(pair[e] for pair,e in zip(components,(0,)+flip))
        if R.bit_count() in (a,b) and all((f&R).bit_count() in (1,f.bit_count()-1) for f in long):
            G = M^u^R
            for f in lines:
                sizes = sorted(k for S in (u,R,G) if (k:=(f&S).bit_count()))
                assert len(sizes)==2 and sizes[0]==1
            return R,G
    return None

masks = [(n,sum(1<<i for i in t)) for n in range(8,13) for t in combinations(range(15),n)]
assert len(masks)==16263
delta = [0,0]+[comb(k-1,2) for k in range(2,16)]
def nice(flats):
    nontrivial = [f for f in flats if f.bit_count()>2]
    result = []
    for n,M in masks:
        s = comb(n,2)-sum(delta[(f&M).bit_count()] for f in nontrivial)
        D = (n-1)**2-4*(s-n+1)
        if D<0 or (d:=isqrt(D))**2!=D or (n-1-d)%2:
            continue
        a = (n-1-d)//2
        b = n-1-a
        if not 0<a<=b:
            continue
        lines = [g for f in flats if (g:=f&M).bit_count()>=2]
        opts = [(u,pi) for u in bits(M) if (pi:=partition(M,u,lines,a,b))]
        if opts:
            Q = tuple(1+min(k,a,b,n-1-k) for k in range(n))
            result.append((M,Q,opts))
    return result

def lattice(B,S,columns,allrows):
    # Intersection of any two principal upsets must be principal.
    cols = {h:(allrows^c if h&B else c) for h,c in columns.items()}
    up = []
    for x in S:
        A = allrows
        m = x^B
        while m:
            h = m&-m
            A &= cols[h]
            m ^= h
        up.append(A)
    principal = set(up)
    assert len(principal)==len(S)
    return all((A&D) in principal for i,A in enumerate(up) for D in up[:i])

def check(seeds,topes):
    passed = 0
    fail = []
    witness = sha256()
    for M,Q,opts in seeds:
        S = sorted({x&M for x in topes})
        assert len(S)==2*sum(Q)
        allrows = (1<<len(S))-1
        columns = {h:sum(1<<j for j,x in enumerate(S) if h&x) for h in bits(M)}
        known = {}
        Sset = set(S)
        for u,pi in opts:
            side = [x for x in S if not x&u]
            balanced = 0
            for B in side:
                if B^u not in Sset:
                    continue  # U's leading coefficient forces this antipodal chamber.
                h = [0]*len(Q)
                for x in side:
                    h[(x^B).bit_count()] += 1
                if tuple(h)!=Q:
                    continue
                balanced += 1
                k = min(B,B^M)
                if k not in known:
                    known[k] = lattice(B,S,columns,allrows)
                if known[k]:
                    passed += 1
                    witness.update(f"{M},{u},{B};".encode())
                    break
            else:
                fail.append((M,u,pi,balanced))
    return passed,fail,witness.hexdigest()[:16]

cache, census, totals, failures = {}, Counter(), Counter(), []
for typ,(ss,reps) in enumerate(types):
    for code,weight in reps:
        flats,topes = geometry(ss,code)
        if flats not in cache:
            cache[flats] = nice(flats)
        seeds = cache[flats]
        k = sum(len(opts) for M,Q,opts in seeds)
        p,f,w = check(seeds,topes)
        assert k==p+len(f)
        census[len(seeds),k,p] += weight
        totals["representative choices"] += k
        totals["representative passes"] += p
        failures.extend((typ,code,*row) for row in f)
        print("type/code/weight",typ,code,weight,"seeds/choices/passes",len(seeds),k,p,
              "digest",w,"first failure",f[:1],flush=True)

print("Censuses:",sorted(census.items()))
print("Logged-total census matches:",[(x,y) for x in sorted(census) for y in sorted(census)
      if x<=y and x[0]+y[0]==780 and x[1]+y[1]==4368])
print("Totals:",dict(totals),"failures",len(failures),failures[:12])
```
