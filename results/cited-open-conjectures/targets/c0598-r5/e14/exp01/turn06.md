```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

E = list(combinations(range(1, 6), 2))
eid = {e:k for k,e in enumerate(E)}
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def vertices(S):
    return sum(1 << v for v in S)

def graph(h,w):
    A = [0]*11
    for u,v in combinations(range(11),2):
        if u==0:
            e = v<=5
        elif v<=5:
            e = not (h>>eid[u,v]&1)
        elif u<=5:
            e = v==u+5
        else:
            e = w>>eid[u-5,v-5]&1
        if e:
            A[u] |= 1<<v
            A[v] |= 1<<u
    return A

# Independent seed enumeration: each possible ordered induced path gives
# a forbidden subcube of (complement mask, witness mask).
cubes = set()
for p in permutations(range(11),6):
    if p[0]>p[-1]:
        continue
    hm = hv = wm = wv = 0
    for i,j in combinations(range(6),2):
        u,v = sorted((p[i],p[j]))
        e = j==i+1
        if 1<=u<v<=5:
            b = 1<<eid[u,v]
            hm |= b
            if not e: hv |= b
        elif u>=6:
            b = 1<<eid[u-5,v-5]
            wm |= b
            if e: wv |= b
        elif e != ((u==0 and v<=5) or (1<=u<=5 and v==u+5)):
            break
    else:
        cubes.add((hm,hv,wm,wv))
@lru_cache(None)
def subcube(wm,wv):
    return sum(1<<w for w in range(1024) if w&wm==wv)
H = [15,29,31,58,59,62,63,126,127,185,187,191,207,220,221,223,254,255,495,511,1023]
seeds = []
labeled = 0
for h in H:
    banned = 0
    for hm,hv,wm,wv in cubes:
        if h&hm==hv:
            banned |= subcube(wm,wv)
    ws = set(bits(((1<<1024)-1)^banned))
    labeled += len(ws)
    for w in sorted(ws):
        orbit = set()
        for p in permutations(range(1,6)):
            f = [1<<eid[tuple(sorted((p[i-1],p[j-1])))] for i,j in E]
            if sum(f[k] for k in bits(h))==h:
                orbit.add(sum(f[k] for k in bits(w)))
        if w==min(orbit):
            seeds.append((h,w))
assert (labeled,len(seeds))==(27,19)
print("independent path-subcube enumeration:",len(cubes),"subcubes;",labeled,"patterns;",seeds,flush=True)

# Triangular edge coding: edges incident to the last vertex are high bits.
def tri(u,v):
    return v*(v-1)//2+u
def code(A,S):
    return sum(((A[u]>>v)&1)<<tri(i,j)
               for (i,u),(j,v) in combinations(enumerate(S),2))
P6 = set()
for p in permutations(range(6)):
    P6.add(sum(1<<tri(*sorted((u,v))) for u,v in zip(p,p[1:])))
assert len(P6)==360
one,two = {},{}
for b in P6:
    one.setdefault(b&1023,set()).add(b>>10)
    two.setdefault(b&63,{}).setdefault((b>>6)&15,set()).add(((b>>10)&15,b>>14))

def columns(X,n):
    return [sum(1<<k for k,x in enumerate(X) if x>>v&1) for v in range(n)]
def classes(Y,F,S):
    a = [F]
    for v in S:
        a = [m&~Y[v] for m in a]+[m&Y[v] for m in a]
    return a
def private(x):
    t = x&63
    return t if t and not t&1 and t.bit_count()==1 else 0

def domains(A,indep):
    X = [x for x in range(2048) if x&63 and not (
        indep and private(x) and any(x>>v&1 and private(x)!=private(A[v]) for v in range(6,11)))]
    F = keep = (1<<len(X))-1
    Y = columns(X,11)
    for S in combinations(range(11),5):
        rules = one.get(code(A,S))
        if rules:
            a = classes(Y,F,S)
            for m in rules: keep &= ~a[m]
    X = [X[k] for k in bits(keep)]
    F = (1<<len(X))-1
    Y = columns(X,11)
    R = [[F]*len(X) for _ in (0,1)]
    if indep:
        pcs = {}
        for k,x in enumerate(X):
            q = private(x)
            pcs[q] = pcs.get(q,0)|(1<<k)
        for k,x in enumerate(X):
            if private(x):
                R[1][k] &= pcs[0]|pcs[private(x)]
    for S in combinations(range(11),4):
        rules = two.get(code(A,S))
        if not rules: continue
        a = classes(Y,F,S)
        for u,pairs in rules.items():
            if not a[u]: continue
            z = [0,0]
            for v,e in pairs: z[e] |= a[v]
            if z[0] or z[1]:
                for k in bits(a[u]):
                    R[0][k] &= ~z[0]
                    R[1][k] &= ~z[1]
    return X,Y,R,F

def comps(A,S):
    while S:
        seen = front = S&-S
        while front:
            v = next(bits(front))
            front ^= 1<<v
            more = S & ~seen & ~A[v]
            seen |= more
            front |= more
        yield seen
        S &= ~seen

def prune(A,X,Y,R,F):
    obligations = set()
    conditional = [set() for _ in X]
    @lru_cache(None)
    def all_seen(S):
        if not S: return F
        v = next(bits(S))
        return Y[v] & all_seen(S^(1<<v))
    for size in range(1,6):
        for vs in combinations(range(11),size):
            s = covered = vertices(vs)
            missed = F
            for v in vs:
                covered |= A[v]
                missed &= ~Y[v]
            co = list(comps(A,s))
            if covered==2047 and (size<=3 or len(co)>1):
                if not missed: return 0,vs
                obligations.add(missed)
                for k in bits(F^missed):
                    conditional[k].add(missed & (R[0][k]|R[1][k]))
            if size==5: continue
            xset = all_seen(2047^covered)
            if size>=3:
                allowed = 0
                for c in co: allowed |= all_seen(c)
                xset &= allowed
            for k in bits(xset):
                conditional[k].add(missed & R[0][k])
    L = F
    while True:
        if any(not (a&L) for a in obligations): return 0,None
        M = sum(1<<k for k in bits(L) if all(a&L for a in conditional[k]))
        if M==L: return M,None
        L = M

def game(A,X,Y,R,L,regime):
    # If a class empties, give the first losing opening and an exact
    # finite-horizon trace: surviving robber positions in that opening.
    Cs = [C for C in combinations_with_replacement(range(11),3)
          if regime=="all" or
          (0 in C and (regime=="center" or (C[-1]<=5 and len(set(C))==3)))]
    closed = [a|1<<v for v,a in enumerate(A)]
    adj = [closed[v]|((Y[v]&L)<<11) for v in range(11)]
    adj += [x|(((R[1][k]|1<<k)&L)<<11) for k,x in enumerate(X)]
    allstates = 2047|(L<<11)
    T = [allstates & ~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
    ids = {c:k for k,c in enumerate(Cs)}
    Ds = []
    for C in Cs:
        to = {tuple(sorted(d)) for d in product(*(bits(closed[v]) for v in C))}
        Ds.append([ids[d] for d in to if d in ids])
    history = []
    @lru_cache(None)
    def reach(m):
        z = 0
        for v in bits(m): z |= adj[v]
        return z
    while True:
        history.append(T)
        if 0 in T:
            k = T.index(0)
            return Cs[k],[U[k].bit_count() for U in history]
        V = [reach(m) for m in T]
        U = []
        for m,ds in zip(T,Ds):
            for d in ds:
                m &= V[d]
                if not m: break
            U.append(m)
        if U==T: return None
        T = U

tot = Counter()
for h,w in sorted(seeds,key=lambda hw:not hw[1]):
    A = graph(h,w)
    X,Y,R,F = domains(A,not w)
    answer = None
    for stage in ("no-structural-pruning","domination-pruning"):
        L,subset = (F,None) if stage=="no-structural-pruning" else prune(A,X,Y,R,F)
        if not L:
            answer = (stage,"structural contradiction",subset)
            break
        for regime in ("star","center","all"):
            win = game(A,X,Y,R,L,regime)
            if win:
                answer = (stage,regime,win)
                break
        if answer: break
    label = answer[:2] if answer else ("unresolved",)
    tot[label] += 1
    print("seed",h,w,"types",len(X),"used",L.bit_count(),"certificate",answer,flush=True)
print("summary",dict(tot))
```
