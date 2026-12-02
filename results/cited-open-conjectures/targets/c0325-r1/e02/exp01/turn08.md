```python
from itertools import combinations, product
from collections import Counter
from math import comb, isqrt

# Finish the same test for secant arrangements with collinear hexagon vertices.
# Each ternary code supplies, in lexicographic order, the signs not already
# fixed by the point brackets and the incidences of the distinct secants.
specs = [
    ("----+-----0000000000",[0]), ("---0+-----+-----0000",[0]),
    ("----+-----+-----0000",[0]), ("-0++-0+-----0------0",[0]),
    ("-+++-0+-----0------0",[0]), ("-+++0++-----0------0",[0,1]),
    ("-+++-++-----0------0",[0,1]), ("+++++-----0--------0",[8]),
    ("+0+++-----+--------0",[0,3]), ("+++++-----+--------0",[8,251,494]),
    ("----+-----++-------0",[648,675,621,702,651,678,624,595,598]),
    ("+0---++----++-----0-",[234,477,478]),
    ("+----++----++-----0-",[234,477,720,235,478])
]
edges = list(combinations(range(6),2))
P = list(combinations(range(6),3))
def parity(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))
def bits(m):
    while m:
        h = m & -m
        yield h
        m ^= h

def geometry(ss,code):
    p = {t:"-0+".index(c)-1 for t,c in zip(P,ss)}
    def br(t):
        return parity(t)*p[tuple(sorted(t))] if len(set(t))==3 else 0
    inc = [sum(1<<v for v in range(6) if br((*e,v))==0) for e in edges]
    ids = sorted({inc.index(f) for f in inc})
    F = [inc[i] for i in ids]
    E = [edges[i] for i in ids]
    n = len(E)
    full = (1<<n)-1
    d = [[[0]*n for _ in E] for _ in E]
    for t in combinations(range(n),3):
        for r in range(3):
            i,j,k = (t[(r+s)%3] for s in range(3))
            common = F[i]&F[j]
            if not common:
                continue
            assert common.bit_count()==1
            a = common.bit_length()-1
            b = next(v for v in E[i] if v!=a)
            c = next(v for v in E[j] if v!=a)
            z = next(v for v in range(6) if not F[i]>>v&1)
            w = next(v for v in range(6) if not F[j]>>v&1)
            u = (br((*E[i],z))*br((a,b,z))*br((*E[j],w))*br((a,c,w))
                 *br((a,b,c))*br((*E[k],a)))
            break
        else:
            u = code%3-1
            code //= 3
        i,j,k = t
        d[i][j][k]=d[j][k][i]=d[k][i][j]=u
        d[j][i][k]=d[k][j][i]=d[i][k][j]=-u
    assert code==0
    flats,topes = set(),set()
    for i,j in combinations(range(n),2):
        v = d[i][j]
        L = sum(1<<k for k,z in enumerate(v) if not z)
        if L in flats:
            continue
        flats.add(L)
        w = next(k for k in range(n) if v[k])
        fixed = sum(1<<k for k,z in enumerate(v) if z>0)
        for h in bits(L):
            k = h.bit_length()-1
            pos = sum(1<<l for l in range(n) if not v[l] and d[k][l][w]*v[w]>0)
            for A in (pos,L^h^pos):
                m = fixed|A
                topes.update((m,m|h,full^m,full^(m|h)))
    assert len(topes)==2+2*sum(f.bit_count()-1 for f in flats)
    return n,tuple(sorted(flats)),tuple(sorted(topes))

def nice(N,F):
    rich = [f for f in F if f.bit_count()>2]
    delta = [0,0]+[comb(i-1,2) for i in range(2,N+1)]
    seeds = []
    for M in range(1,1<<N):
        n = M.bit_count()
        if n<3:
            continue
        big = [g for f in rich if (g:=f&M).bit_count()>=3]
        if M in big:
            continue
        same = sum(delta[g.bit_count()] for g in big)
        D = (n-1)**2-4*(comb(n,2)-same-n+1)
        if D<0 or (d:=isqrt(D))**2!=D or (n-1-d)%2:
            continue
        a = (n-1-d)//2
        b = n-1-a
        if not 0<a<=b:
            continue
        assert same==comb(a,2)+comb(b,2)
        opts = []
        for u in bits(M):
            through = [g^u for g in big if g&u]
            away = [(g,g.bit_count()-1) for g in big if not g&u]
            for red in combinations(bits(M^u),a):
                R = sum(red)
                if any((R&f) not in (0,f) for f in through):
                    continue
                if any((R&f).bit_count() not in (1,k) for f,k in away):
                    continue
                G = M^u^R
                # Independently check both niceness requirements on *all*
                # rank-two flats; rank one and the top have singleton blocks.
                for f in F:
                    line = f&M
                    if line.bit_count()>=2:
                        v = [(x&line).bit_count() for x in (u,R,G)]
                        assert 0 in v and 1 in v
                opts.append((u,R,G))
                break
        if opts:
            Q = tuple(1+min(i,a,b,n-1-i) for i in range(n))
            seeds.append((M,Q,opts))
    return seeds

def lattice(S,B):
    T = [x^B for x in S]
    up = [sum(1<<i for i,y in enumerate(T) if x&y==x) for x in T]
    principal = set(up)
    assert len(principal)==len(S) and 0 in T
    return all((A&D) in principal for i,A in enumerate(up) for D in up[:i])

def target_test(S,Q,u):
    n = len(Q)
    side = [x for x in S if not x&u]
    ss = set(S)
    for B in side:
        if B^u not in ss:
            continue
        h = [0]*n
        for x in side:
            h[(x^B).bit_count()] += 1
        if tuple(h)==Q and lattice(S,B):
            return B
    return None

shape_cache = {}
pack = []
for m in range(256):
    t = [0]*256
    for s in range(1,256):
        h = s&-s
        t[s] = t[s^h] | ((1<<(m&(h-1)).bit_count()) if h&m else 0)
    pack.append(t)
def check(seeds,C):
    count,failed = Counter(),[]
    for M,Q,opts in seeds:
        lo,hi = M&255,M>>8
        L,U = pack[lo],pack[hi]
        sh = lo.bit_count()
        sparse = {x&M for x in C}
        B0 = min(sparse)
        S = tuple(sorted(L[y&255]|(U[y>>8]<<sh) for y in (x^B0 for x in sparse)))
        assert len(S)==2*sum(Q) and S[0]==0
        count["seeds"] += 1
        for u,R,G in opts:
            h = 1<<(M&(u-1)).bit_count()
            key = (S,Q,h)
            if key not in shape_cache:
                shape_cache[key] = target_test(S,Q,h)
            count["choices"] += 1
            if shape_cache[key] is not None:
                count["passes"] += 1
            else:
                failed.append((M,u,R,G))
    return count,failed

cache,total,failures = {},Counter(),[]
for ss,codes in specs:
    subtotal = Counter()
    for code in codes:
        N,F,C = geometry(ss,code)
        if (N,F) not in cache:
            cache[N,F] = nice(N,F)
        ct,f = check(cache[N,F],C)
        subtotal.update(ct)
        failures.extend((ss,code,*row) for row in f)
    total.update(subtotal)
    print(ss,"codes",len(codes),"seeds/choices/passes",
          tuple(subtotal[k] for k in ("seeds","choices","passes")),flush=True)
print("Degenerate totals",dict(total),"distinct marked chamber tests",len(shape_cache),
      "failures",len(failures),failures[:12],flush=True)

# A reproducible integer control using exactly the block labels in the log.
# The deconed vertices are (s,s²), and n_ij = (s_i+s_j,-1,-s_i*s_j).
s = [0,1,3,7,16,37]
labels = [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4)]
H = [(s[i]+s[j],-1,-s[i]*s[j]) for i,j in labels]
def cross(p,q):
    a,b,c = p
    x,y,z = q
    return b*z-c*y,c*x-a*z,a*y-b*x
def dot(p,q):
    return sum(a*b for a,b in zip(p,q))
S,F = set(),set()
for i,j in combinations(range(8),2):
    v = cross(H[i],H[j])
    f = sum(1<<k for k,h in enumerate(H) if dot(v,h)==0)
    F.add(f)
    for h in bits(f):
        k = h.bit_length()-1
        d = cross(v,H[k])
        for a,b in product((-1,1),repeat=2):
            x = sum(1<<l for l,w in enumerate(H)
                    if (dot(w,v) or a*dot(w,d) or b*dot(w,H[k]))>0)
            S.update((x,255^x))
assert len(S)==2+2*sum(f.bit_count()-1 for f in F)
for f in F:
    v = [(f&block).bit_count() for block in (1,30,224)]
    assert 0 in v and 1 in v
assert all(dot(h,(0,1,0))<0 for h in H)
Q = (1,2,3,4,4,3,2,1)
S = tuple(sorted(S))
assert target_test(S,Q,1)==0
G = tuple(x|((y>>1)<<8) for x in S for y in S if x&1==y&1)
assert len(G)==len(set(G))
hist = tuple(sum(m.bit_count()==k for m in G) for k in range(16))
assert lattice(G,0)
print("Explicit control:",H,"base (0,1,0), masks (singleton,private,private)=(1,30,224)",
      "rank-two flat masks",sorted(F),"seed regions",len(S),"Q",Q,
      "glued regions/pairs checked",len(G),comb(len(G),2),"glued histogram",hist)
```
