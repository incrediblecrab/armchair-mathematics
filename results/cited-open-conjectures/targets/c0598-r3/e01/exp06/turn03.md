```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import or_

A = tuple(7 << (3*j) for j in range(4))
T = [sum(1<<j for j in t) for l in range(4) for t in combinations(range(12),l)]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def adj(V):
    return [sum(1<<j for j,w in enumerate(V) if i!=j and not v&w)
            for i,v in enumerate(V)]
def path(H):
    def dfs(v,U,k):
        opt=H[v]&U
        if k==1: return bool(opt)
        R=U&~H[v]
        return any(dfs(w,R,k-1) for w in bits(opt))
    F=(1<<len(H))-1
    return any(dfs(i,F^(1<<i),5) for i in range(len(H)))

# Exact pursuit with cops confined to compulsory fixed triples B; for
# envelope E allow the robber every move between disjoint fixed traces.
# This gives the robber extra power if the anonymous pool is small.
def game(B,E,m):
    C=list(combinations_with_replacement(range(len(B)),m))
    ix={c:i for i,c in enumerate(C)}
    moves=[tuple(bits(n|1<<i)) for i,n in enumerate(adj(B))]
    D=[tuple({ix[tuple(sorted(d))] for d in product(*(moves[i] for i in c))})
       for c in C]
    I={v:i for i,v in enumerate(E)}
    O=[reduce(or_,(1<<I[B[i]] for i in c)) for c in C]
    H=[n|1<<i for i,n in enumerate(adj(E))]
    F=(1<<len(H))-1
    W=O
    for depth in range(1,10000):
        cache={}
        Q=[]
        for o,w in zip(O,W):
            if w not in cache:
                free=F^w
                cache[w]=sum(1<<i for i,n in enumerate(H) if not n&free)
            Q.append(o|cache[w])
        V=[reduce(or_,(Q[j] for j in ds),0) for ds in D]
        if F in V: return depth
        if W==V: return None
        W=V
    raise AssertionError

parts=((0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2))
digs=tuple((0,x,y) for x,y in product(range(3),repeat=2))
others=[tuple(i for i in range(4) if i!=j) for j in range(4)]
def norm(c,j,s):
    if j<s: return tuple((v-c[0])%3 for v in c)
    d={}
    return tuple(d.setdefault(v,len(d)) for v in c)
def transforms(c,s):
    for i in range(4):
        yield tuple(norm(tuple((v+(i==r))%3 for r,v in zip(others[j],c[j])),j,s)
                    if j<s else c[j] for j in range(4))
    yield tuple(tuple(-v%3 for v in col) if j<s else col for j,col in enumerate(c))
    for h in range(3):
        if h+1==s: continue
        p=list(range(4)); p[h],p[h+1]=p[h+1],p[h]
        yield tuple(norm(tuple(c[p[j]][others[p[j]].index(p[i])] for i in others[j]),j,s)
                    for j in range(4))
def shift(t,s):
    a=0
    for j in bits(t):
        a |= 1<<(3*(j//3)+(j%3+(j//3<s))%3)
    return a
def orbit(t,s):
    u=shift(t,s)
    return tuple(sorted({t,u,shift(u,s)}))

for s in (4,3,2,1):
    unused=set(product(*([digs]*s+[parts]*(4-s))))
    orbT=sorted({orbit(t,s) for t in T})
    stats=Counter(); weighted=Counter(); hard=[]; sizes=Counter()
    while unused:
        seed=min(unused); unused.remove(seed); stack=[seed]; weight=0
        while stack:
            c=stack.pop(); weight+=1
            for z in transforms(c,s):
                if z in unused:
                    unused.remove(z); stack.append(z)
        R=[sum(1<<(3*j+seed[j][others[j].index(i)]) for j in others[i])
           for i in range(4)]
        B=list(A)+[x for r in R for x in orbit(r,s)]
        if path(adj(B)):
            label="P6 in compulsory orbit core"
        else:
            E=B[:]
            for orb in orbT:
                if orb[0] in B: continue
                # One common anonymous completion for this orbit. Any mask
                # retaining the trace has these vertices if it has any.
                q=3-orb[0].bit_count()
                anon=((1<<q)-1)<<12
                if not path(adj(B+[t|anon for t in orb])):
                    E.extend(orb)
            sizes[len(E)]+=1
            d=game(B,E,3)
            if d is None:
                db=game(B,B,3)
                label="envelope undecided; base depth "+str(db)
                hard.append((''.join(str(v) for col in seed for v in col),len(E)))
            else: label="uniform 3-cop bound, depth "+str(d)
        stats[label]+=1; weighted[label]+=weight
    print("shift",s,"reduced core orbits",dict(stats),"weighted",dict(weighted),
          "envelope sizes",dict(sorted(sizes.items())),"hard",hard,flush=True)
```
