```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
from sympy.combinatorics import Permutation, PermutationGroup

# Independent replay of the directional exclusions for m=6,7,8.
# Group h parallel pairs into floor(h/2) quartets. Unlike a test
# of two partial blocks alone, test EVERY even set of partial blocks.
start = monotonic()
ALL = (1 << 64)-1
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
low=[sum(1<<x for x in range(64) if not x&(1<<i)) for i in range(6)]
@lru_cache(maxsize=180000)
def tr(s,x):
    if s in (0,ALL): return s
    for i in bits(x):
        b=1<<i
        s=((s&low[i])<<b)|((s&(ALL^low[i]))>>b)
    return s
def put(D,x,w):
    return tuple(s|(tr(D[k-w],x) if k>=w else 0) for k,s in enumerate(D))
def guaranteed(n):
    return n//4-1 if n>=20 and n%4==0 else max(0,(n-5)//4)

def sym(A):
    S=sorted(set(A))
    r=max(A).bit_length()
    gens=[]
    for a,b in combinations(S,2):
        if A.count(a)!=A.count(b): continue
        def f(x): return b if x==a else a if x==b else x
        g=[0]
        for j in range(6):
            v=(f(1<<j)^f(0)) if j<r else 1<<j
            g += [x^v for x in g]
        if len(set(g))==64 and all(g[x]^f(0)==f(x) for x in S):
            gens.append(Permutation(g))
    for j in range(r,6):
        for i in range(6):
            if i!=j:
                gens.append(Permutation([x^((1<<i) if x&(1<<j) else 0)
                                         for x in range(64)]))
    return PermutationGroup(gens)

spaces={frozenset([0])}
front=spaces.copy()
while front:
    more=set()
    for H in front:
        for x in range(1,64):
            if x not in H: more.add(H|frozenset(y^x for y in H))
    front=more-spaces
    spaces |= front
spaces=sorted([sorted(H-{0}) for H in spaces if len(H)>1],key=lambda H:(len(H),H))
def cut(U,n):
    for H in spaces:
        c=64//(len(H)+1)
        q,r=divmod(n,c)
        need=c*comb(q,2)+r*q
        got=sum(U[d] for d in H)
        if got<need:
            B=[]
            span={0}
            for d in H:
                if d not in span:
                    B.append(d)
                    span|={x^d for x in span}
            return B,dict(sorted(Counter(U[d] for d in H).items())),got,need

def audit(A):
    m=len(A)
    n=42-2*m
    G=sym(A)
    orbs={x:sum(1<<v for v in o) for o in G.orbits() for x in o}
    @lru_cache(maxsize=50000)
    def layers(C):
        if C: return put(layers(C[:-1]),C[-1],2)
        D=(1,)+(0,)*20
        for a in A: D=put(D,a,1)
        return D

    @lru_cache(None)
    def quartets(t):
        result=set()
        def visit(C,H):
            if len(C)==t:
                result.add(C)
                return
            D=layers(C)
            bad=D[2]|D[10]|D[18]
            for orb in H.orbits():
                x=min(orb)
                if (not C or x>C[-1]) and not (bad>>x)&1:
                    visit(C+(x,),H.stabilizer(x) if len(C)+1<t else H)
        visit((),G)
        return sorted(result)

    def possible(C,d,h):
        dummy=len(C)
        @lru_cache(None)
        def allowed(J):
            # For one selected offset pair from every block in J,
            # all 2^k endpoint choices must avoid outside completions.
            l=len(J)
            D=layers(tuple(x for i,x in enumerate(C) if i not in J))
            s=0
            for w in (4,12,20):
                if w>=l: s|=D[w-l]
            s=ALL^(tr(s,d) if l%4==2 else s)
            for i in J:
                if i!=dummy: s &= tr(s,C[i]^d)
            return s
        for I in combinations(range(len(C)),h//2):
            J=I+((dummy,) if h%2 else ())
            if any(not allowed(K) for K in combinations(J,2)): continue
            def values(k,X):
                if k==len(J): return True
                s=ALL
                # Last partial block closes all even masks ending here.
                for l in range(1,k+1,2):
                    for P in combinations(range(k),l):
                        y=0
                        for z in P: y^=X[z]
                        s &= tr(allowed(tuple(J[z] for z in P)+(J[k],)),y)
                        if not s: return False
                return k+1==len(J) or any(values(k+1,X+(v,)) for v in bits(s))
            if values(1,(0,)): return True
        return False

    cap=9 if m//2+guaranteed(n-20)>=4 else 10
    U=[0]+[cap]*63
    critical={8:6,7:6,6:8}[m]
    for h in [critical]+[x for x in range(cap,2,-1) if x!=critical]:
        needed=sum(1<<v for v in range(1,64) if U[v]>=h)
        if not needed: continue
        t=h//2+guaranteed(n-2*h)
        for C in quartets(t):
            for d in bits(needed):
                if (needed>>d)&1 and possible(C,d,h):
                    needed &= ~orbs[d]
            if not needed: break
            if monotonic()-start>266: raise TimeoutError
        for d in bits(needed): U[d]=h-1
        hit=cut(U,n)
        if hit: return hit
    return None

roots=[
 (0,1,2,4,8,16,32,15),(0,1,2,4,8,16,32,63),
 (0,1,2,4,8,16,15,16),(0,1,2,4,8,16,15,0),
 (0,1,2,4,8,16,32,0),(0,1,2,4,8,15,0,0),
 (0,1,2,4,8,16,15),(0,1,2,4,8,16,32),
 (0,1,2,4,8,15,0),(0,1,2,4,8,16,0),(0,1,2,4,8,0,0),
 (0,1,2,4,8,15),(0,1,2,4,8,16),(0,1,2,4,8,0),(0,1,2,4,0,0)]
hits=Counter()
try:
    for A in roots:
        result=audit(A)
        hits[len(A)]+=int(result is not None)
        print("A",A,"(cut basis, capacity histogram, capacity, required)",result,
              "sec",round(monotonic()-start,1),flush=True)
except TimeoutError:
    print("time limit in",A,"no conclusion for this root",flush=True)
print("independently certified roots by m",dict(sorted(hits.items())))
```
