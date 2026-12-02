```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, gcd
import sympy as sp

# Exhaust corank five with a distinguished unordered pair of 3-circuits
# intersecting in exactly one element, through dual rank 16. The two
# defining row words give quotient coordinates 8 and 16. Outside their
# common 3-dimensional kernel there are exactly 2,2,1 labelled copies
# in quotient classes 8,16,24; their low coordinates may repeat.
T = 16
G = []
for a,b,c in permutations(range(1,8),3):
    if c != a^b:
        G.append(tuple((a if x&1 else 0) ^ (b if x&2 else 0) ^
                       (c if x&4 else 0) for x in range(8)))
assert len(G)==168 and G[0]==tuple(range(8))
gi = {p:i for i,p in enumerate(G)}
inv = [gi[tuple(p.index(v) for v in range(8))] for p in G]

bags = [tuple(z) for n in range(3) for z in combinations_with_replacement(range(8),n)]
single = [z for z in bags if len(z)<=1]
def move(a,p):
    return tuple(sorted(p[v] for v in a))
tr = {(a,u):tuple(sorted(x^u for x in a)) for a in bags for u in range(8)}
shell = []
sid = {}
for A,B,C in product(bags,bags,single):
    if (A,B,C) in sid:
        continue
    h = len(shell)
    shell.append((A,B,C))
    for u,v in product(range(8),repeat=2):
        a,b,c = tr[A,u],tr[B,v],tr[C,u^v]
        sid[a,b,c] = sid[b,a,c] = h
assert len(sid)==len(bags)**2*len(single)
ns = len(shell)
sact = [[sid[tuple(move(a,p) for a in sh)] for sh in shell] for p in G]
sdel,smult,sn,full = [],[],[],[]
for h,sh in enumerate(shell):
    ch = Counter()
    for j,a in enumerate(sh):
        for k in range(len(a)):
            t = sh[:j]+(a[:k]+a[k+1:],)+sh[j+1:]
            ch[sid[t]] += 1
    sdel.append(tuple(ch.items()))
    mu = Counter(v^z for z,a in zip((8,16,24),sh) for v in a)
    smult.append(mu)
    sn.append(sum(mu.values()))
    full.append(tuple(map(len,sh))==(2,2,1))

@lru_cache(None)
def satlas(stab):
    canon = [min(sact[p][h] for p in stab) for h in range(ns)]
    types = [[] for _ in range(6)]
    for h,v in enumerate(canon):
        if h==v:
            types[sn[h]].append(h)
    return canon,types

# GL(3,2)-orbits of the seven unrestricted kernel multiplicities;
# store transporters, since a kernel deletion also moves the shell.
shift = [0]+[5*(v-1) for v in range(1,8)]
unit = [1<<j for j in shift]
decode = lambda b: tuple((b>>j)&31 for j in shift[1:])
shifts = [tuple(shift[v] for v in p[1:]) for p in G]
stab = [tuple(range(168))]
cores = [0]
total = {0:(0,0)}
klayers = [[0]]
kdel = [()]
for n in range(1,T+1):
    layer = []
    for i in klayers[-1]:
        for v in range(1,8):
            b = cores[i]+unit[v]
            if b in total:
                continue
            j = len(cores)
            m = decode(b)
            images = [sum(t<<k for t,k in zip(m,js)) for js in shifts]
            for p,y in enumerate(images):
                total[y] = (j,inv[p])
            total[b] = (j,0)
            cores.append(b)
            stab.append(tuple(p for p,y in enumerate(images) if y==b))
            kdel.append(tuple((*total[b-unit[z]],a) for z,a in enumerate(m,1) if a))
            layer.append(j)
    klayers.append(layer)
    assert sum(168//len(stab[i]) for i in layer)==comb(n+6,6)
assert len(total)==comb(T+7,7)
print("Shear/swap shell types",ns,"kernel orbits",len(cores),flush=True)

def vmask(vs):
    return sum(1<<(v-1) for v in vs)
def points(s):
    while s:
        b = s&-s
        yield b.bit_length()
        s -= b
words = [vmask(v for v in range(1,32) if (u&v).bit_count()%2) for u in range(32)]
kattr = []
for b in cores:
    m = decode(b)
    kattr.append(tuple(vmask(i for i,v in enumerate(m,1) if pred(v))
                       for pred in (lambda x:x>0,lambda x:x==1,lambda x:0<x<=2)))
sattr = [tuple(vmask(v for v,n in mu.items() if pred(n))
               for pred in (lambda x:x>0,lambda x:x==1,lambda x:0<x<=2)) for mu in smult]
@lru_cache(None)
def meta(s):
    W = {x&s for x in words}
    rank = len(W).bit_length()-1
    one = sum(w for w in W if w.bit_count()==1)
    two = tuple(w for w in W if w.bit_count()==2)
    triangles = all(not any(z and z!=u and z&u==z for z in W)
                    for u in (words[8]&s,words[16]&s))
    span = {0:0}
    for v in points(s):
        if v not in span:
            bit = len(span)
            span.update({x^v:y|bit for x,y in span.items()})
    components = [1<<i for i in range(rank)]
    for v in points(s):
        a = span[v]
        components = [c for c in components if not c&a]+[sum(c for c in components if c&a)]
    return rank,one,two,triangles,len(components)==1

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [v//d for v in a]

@lru_cache(None)
def sturm(g):
    a = prim(list(g))
    seq = [a]
    if len(a)>1:
        seq.append(prim([i*a[i] for i in range(1,len(a))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            k = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*v for v in a]
            for i,v in enumerate(b):
                a[k+i] -= c*v
            a = prim(a)
        if not a:
            sq = sp.Poly.from_list(list(reversed(g)),sp.Symbol('t'),domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
        seq.append([-x for x in a])
    def variations(xs):
        signs = [z>0 for z in xs if z]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return len(seq[0])-1,variations((-1)**(len(p)-1)*p[-1] for p in seq),variations(p[0] for p in seq)

N = T+5
w = 2*N + factorial(N).bit_length()+3
B = 1<<w
mask,half = B-1,B//2
pw = [1<<(w*j) for j in range(N+1)]
def reverse(z,r):
    a = 0
    for _ in range(r+1):
        v = ((z+half)&mask)-half
        a = (a<<w)+v
        z = (z-v)>>w
    assert z==0
    return a
def gamma(h,r):
    hh = [(h>>(w*i))&mask for i in range(r)]
    assert h>>(w*r)==0 and hh==hh[::-1] and hh[0]>0
    g = []
    for j in range((r-1)//2+1):
        g.append(hh[j]-sum(v*comb(r-1-2*k,j-k) for k,v in enumerate(g)))
    assert min(g)>0
    return tuple(g)

def run():
    prev = {sid[(),(),()]:[0]}
    stats,distinct = Counter(),set()
    example = False
    for n in range(1,N+1):
        now = {}
        for m in range(max(0,n-5),min(n,T)+1):
            for i in klayers[m]:
                canon,types = satlas(stab[i])
                ks,k1,k2 = kattr[i]
                subs = [(j,satlas(stab[j])[0],sact[p],a) for j,p,a in kdel[i]]
                for h in types[n-m]:
                    s,e1,e2 = sattr[h]
                    rank,one,two,tri,connected = meta(ks|s)
                    r = n-rank
                    cyclic = not (one&(k1|e1))
                    test = full[h] and rank==5 and cyclic and tri and r>=9
                    if n==N and not test:
                        continue
                    ch = [(j*ns+cc[pp[h]],a) for j,cc,pp,a in subs]
                    ch += [(i*ns+canon[z],a) for z,a in sdel[h]]
                    A = [0]*n
                    for key,a in ch:
                        src = prev[key]
                        if a==1:
                            A = [x+y for x,y in zip(A,src)]
                        else:
                            A = [x+a*y for x,y in zip(A,src)]
                    for j in range(1,n):
                        A[j],rem = divmod(A[j],n-j)
                        assert rem==0
                    f = 0
                    if cyclic:
                        P = sum(A)
                        f,rem = divmod(1-pw[r]+P-reverse(P,r),B-1)
                        assert rem==0
                        if test:
                            assert r==m
                            g = gamma((-1)**r*f,r)
                            d,vm,v0 = sturm(g)
                            simple = not(one&(k2|e2)) and all(z&~(k1|e1) for z in two)
                            stats[r,connected,simple,len(g)-1,d,vm,v0] += 1
                            distinct.add((r,g))
                            if vm-v0!=d or (r==T and connected and simple and not example):
                                mu = smult[h].copy()
                                mu.update({v:a for v,a in enumerate(decode(cores[i]),1) if a})
                                print("DEFICIT" if vm-v0!=d else "Connected simple example",
                                      "column/multiplicity",sorted(mu.items()),"rank",r,
                                      "gamma ascending",g,"Sturm",(d,vm,v0),flush=True)
                                if vm-v0!=d:
                                    return
                                example = True
                    if n<N:
                        now[i*ns+h] = A+[f]
        prev = now
        if n>=14:
            print("rank",n-5,"pair-marked orbits",sum(a for k,a in stats.items() if k[0]==n-5),
                  "connected and simple",sum(a for k,a in stats.items() if k[:3]==(n-5,True,True)),
                  flush=True)
    print("Distinct (rank,gamma)",len(distinct),"departures from maximal square-free degree, (d,0):",
          [(k,a) for k,a in stats.items() if k[3:]!=((k[0]-1)//2,)*3+(0,)])
run()
```
