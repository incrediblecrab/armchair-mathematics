```python
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import reduce
from operator import or_, and_
from collections import defaultdict, Counter
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(it):
    return sum(1<<j for j in it)
def union(it):
    return reduce(or_, it, 0)
def lift(T,s):
    return mask(T[i] for i in bits(s))
def grow(A,s):
    n = len(A)
    return tuple(a|(((s>>i)&1)<<n) for i,a in enumerate(A))+(s,)

# Relax "triangle-free base" to cleanliness at ONLY a specified subset
# of the four marked biclique vertices. All other triangles are permitted.
# The same necessary test applies to singleton vertices and arbitrary
# nonempty substitutions: a reply bag q must strictly avoid all cop bags.
# For EACH possible frozen pair, q must have a neighbor bag outside their
# closed neighborhoods. Otherwise the mobile cop can dominate the confined
# robber from any neighbor of q. We branch rather than assume this neighbor
# or the common reply already occurs in the marked graph.
I = {k:list(combinations(range(k),2)) for k in (4,5)}
bad5 = defaultdict(set)
bad4 = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    shape = lambda k: mask(j for j,t in enumerate(I[k]) if t in E)
    sub = lambda j,k: mask(i for i in range(k) if (i,j) in E)
    bad5[shape(5)].add(sub(5,5))
    if (4,5) in E:
        bad4[shape(4)][sub(4,4)].add(sub(5,4))
def pat(A,T):
    return mask(k for k,(i,j) in enumerate(I[len(T)]) if A[T[i]]>>T[j]&1)

def types(A,prev,clean):
    n = len(A)
    if prev is None:
        cand = [m for m in range(1<<n) if m&15]
        subs = combinations(range(n),5)
    else:
        cand = prev+[m|(1<<(n-1)) for m in prev]
        subs = (t+(n-1,) for t in combinations(range(n-1),4))
    P = [s for s in cand if not any(A[i]&s for i in bits(clean&s))]
    for T in subs:
        no = bad5.get(pat(A,T))
        if no:
            m = mask(T)
            avoid = {lift(T,t) for t in no}
            P = [s for s in P if (s&m) not in avoid]
    return P

def branch(A,P,clean):
    n = len(A)
    old = (1<<n)-1
    V = (1<<(n+len(P)))-1
    F = list(A)+P.copy()
    for j,p in enumerate(P,n):
        for i in bits(p):
            F[i] |= 1<<j
    for j,p in enumerate(P,n):
        F[j] |= (V^old)&~union(F[i] for i in bits(clean&p))
    for T in combinations(range(n),4):
        rel = bad4.get(pat(A,T))
        if not rel:
            continue
        m = mask(T)
        cl = defaultdict(int)
        for j,p in enumerate(P,n):
            cl[p&m] |= 1<<j
        for s,bs in rel.items():
            left = cl.get(lift(T,s),0)
            if left:
                right = union(cl.get(lift(T,t),0) for t in bs)
                for j in bits(left):
                    F[j] &= ~right
    N = [f|1<<j for j,f in enumerate(F)]
    moves = sorted({tuple(sorted(t)) for t in product(*(bits(N[c]&old) for c in (1,2,3)))})
    best = None
    for T in moves:
        qs = N[4]&~union(N[t] for t in T)
        guard = [V&~(N[a]|N[b]) for a,b in combinations(T,2)]
        choices = 0
        ready = False
        for q in bits(qs):
            needs = [F[q]&s for s in guard]
            if not all(needs):
                continue
            if q>=n:
                choices |= 1<<q
                continue
            missing = [w for w in needs if not w&old]
            if not missing:
                ready = True
                break
            choices |= min(missing,key=int.bit_count)
        if not ready and (best is None or choices.bit_count()<best[0].bit_count()):
            best = choices,T
            if not choices:
                break
    return best

def certify(A):
    # Materialize all three rooted witnesses by using a C4 in every bag.
    # Check the ACTUAL lift, not its quotient, for paths, the one-move
    # exact frozen-pair test at the marked start, and the unrestricted game.
    b = len(A)
    n = 4*b
    V = (1<<n)-1
    G = [union(15<<(4*j) for j in bits(A[i//4])) |
         (1<<(4*(i//4)+(i+1)%4)) | (1<<(4*(i//4)+(i-1)%4)) for i in range(n)]
    N = [s|1<<i for i,s in enumerate(G)]
    adj = [tuple(bits(s)) for s in N]
    def path(v,d,av):
        t = av&G[v]
        if d==5:
            return t.bit_count()
        return sum(path(j,d+1,av&~N[v]) for j in bits(t))
    pc = sum(path(i,1,V^(1<<i)) for i in range(n))
    assert pc==0
    z = np.array(N,dtype=np.uint64)
    safe = np.uint64(V)^(z[:,None,None]|z[None,:,None]|z[None,None,:])
    def step(x,axes):
        w = np.zeros_like(x)
        for i in range(n):
            np.bitwise_or(w,z[i],out=w,where=(x&np.uint64(1<<i))!=0)
        for ax in axes:
            y = np.moveaxis(w,ax,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[list(t)],axis=0)
                                      for t in adj]),0,ax)
        return w&safe
    x = safe
    while True:
        y = step(x,(2,))
        if np.array_equal(x,y):
            break
        x = y
    joint = x & x.transpose(0,2,1) & x.transpose(2,1,0)
    dests = {tuple(sorted(t)) for t in product(*(adj[c] for c in (4,8,12)))}
    killers = sum(not (int(joint[t])&N[16]) for t in dests)
    tri = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
    hist = []
    x = safe
    while True:
        s = x[tri]
        hist.append((sum(int(t).bit_count() for t in s),int(np.count_nonzero(s))))
        y = step(x,(0,1,2))
        if np.array_equal(x,y):
            break
        x = y
    return pc,len(dests),killers,hist

def search(R,clean,deadline,want_tree):
    stack = [(R,None,())]
    splits = closed = capped = 0
    tree = []
    while stack and monotonic()<deadline:
        A,prev,route = stack.pop()
        n = len(A)
        if n>12:
            capped += 1
            continue
        P = types(A,prev,clean)
        if len(P)>650:
            capped += 1
            continue
        br = branch(A,P,clean)
        if br is None:
            return 'finite edge-witness survivor',(splits,closed,capped,len(stack)),A,tree
        s,T = br
        opts = sorted((P[j-n] for j in bits(s)),key=lambda t:(t.bit_count(),t))
        if want_tree:
            tree.append((route,T,opts))
        if not opts:
            closed += 1
            continue
        splits += 1
        banned = set()
        kids = []
        for m in opts:
            kids.append((grow(A,m),[p for p in P if p not in banned],route+(m,)))
            banned.add(m)
        stack.extend(reversed(kids))
    status = 'order-independent exclusion' if not stack and not capped else 'unresolved'
    return status,(splits,closed,capped,len(stack)),None,tree

end = monotonic()+229
cache = {}
for name,edges,swap in (
    ('square',[(0,1),(0,2),(1,3),(2,3)],(0,2,1,3)),
    ('claw omit leaf',[(0,1),(1,2),(1,3)],(0,1,3,2))):
    A = [0]*5
    for u,v in edges+[(0,4)]:
        A[u] |= 1<<v
        A[v] |= 1<<u
    proved = []
    for clean in sorted(range(16),key=lambda s:(-s.bit_count(),s)):
        image = mask(swap[j] for j in bits(clean))
        if image<clean:
            continue
        status,c,G,tree = search(tuple(A),clean,min(end,monotonic()+7),True)
        print(name,"triangle-clean at",list(bits(clean)),status,
              "(splits,closed,capped,pending)",c,flush=True)
        if status=='order-independent exclusion':
            proved += [clean,image]
            if len(tree)<=14:
                print("certificate (earlier-neighbor masks added, cop destination, required alternatives):",
                      tree,flush=True)
        if G is not None:
            key = tuple(a&((1<<i)-1) for i,a in enumerate(G))
            if key not in cache:
                cache[key] = certify(G)
            print("base masks",key,"C4 lift P6 count, distinct moves, exact guard-killing moves,"
                  " unrestricted fixed point:",cache[key],flush=True)
    print(name,"inclusion-minimal clean sets certified sufficient for elimination:",
          [list(bits(s)) for s in sorted(set(proved))
           if not any(t!=s and t&s==t for t in proved)],flush=True)
```
