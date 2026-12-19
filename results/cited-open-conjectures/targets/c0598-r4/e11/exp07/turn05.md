```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

v,x,y=(13,14),(2,3),(1,3)
private={(2,j) for j in range(4,8)}|{(1,j) for j in range(4,7)}
forced={(v,1),(x,1),(y,1),((1,2),0)}|{(p,0) for p in private}
L=[(p,s) for p in [*combinations(range(1,13),2),v] for s in (0,1)
   if (p,1-s) not in forced and
   not (s==0 and bool(set(p)&set(x))!=bool(set(p)&set(y)) and p not in private)]
A=[sum(1<<j for j,(q,t) in enumerate(L) if p!=q and (set(p).isdisjoint(q)^s^t))
   for p,s in L]
B=[a|1<<j for j,a in enumerate(A)]
F=sum(1<<L.index(a) for a in forced)
U=(1<<len(L))-1
def path(S):
    def extend(q,Z):
        u=q[-1]
        for j in bits(A[u]&Z):
            if len(q)==5: return q+(j,)
            p=extend(q+(j,),Z & ~A[u] & ~(1<<j))
            if p: return p
        return ()
    for i in bits(S):
        p=extend((i,),S^(1<<i))
        if p: return p
    return ()

opt=U^F
allow=[U]*len(L)
conflicts=Counter()
for i,j in combinations(bits(opt),2):
    if L[i][0]==L[j][0]:
        why="opposite copies"
    elif path(F|1<<i|1<<j):
        why="P6"
    else:
        continue
    conflicts[why]+=1
    allow[i]^=1<<j
    allow[j]^=1<<i
assert all(not path(F|1<<i) for i in bits(opt))
print("root compatibility conflicts",dict(conflicts),flush=True)

# A triple in the mandatory set either dominates or forces one of its
# still-admissible witnesses to be retained. No negative branch assumptions.
@lru_cache(maxsize=24000)
def choices(R,S):
    options={}
    for T in combinations(bits(R),3):
        W=S&~(B[T[0]]|B[T[1]]|B[T[2]])
        if W&R: continue
        if not W: return ((W,T),)
        options.setdefault(W,T)
    return tuple(sorted(options.items(),key=lambda z:(z[0].bit_count(),z[0],z[1])))

calls=0
def greedy(R,S):
    global calls
    calls+=1
    if calls>70000: raise RuntimeError("tree budget")
    W,T=choices(R,S)[0]
    return (T,[(j,greedy(R|1<<j,S&allow[j])) for j in bits(W)])
def size(tree):
    return 1+sum(size(t) for _,t in tree[1])
def depth(tree):
    return max((1+depth(t) for _,t in tree[1]),default=0)

g=greedy(F,U)
print("greedy proof nodes, witness depth",size(g),depth(g),flush=True)

# Seek a short human-readable certificate, without changing the domain.
@lru_cache(maxsize=30000)
def short(R,S,d):
    opts=choices(R,S)
    if not opts: return None
    if not opts[0][0]: return (opts[0][1],[])
    if not d: return None
    best=None; bestsize=25
    for W,T in opts:
        if W.bit_count()+1>=bestsize: break
        children=[]; sz=1
        for j in bits(W):
            z=short(R|1<<j,S&allow[j],d-1)
            if z is None: break
            children.append((j,z)); sz+=size(z)
            if sz>=bestsize: break
        if len(children)==W.bit_count() and sz<bestsize:
            bestsize=sz; best=(T,children)
    return best
best=g
for d in (1,2):
    h=short(F,U,d)
    if h is not None and size(h)<size(best): best=h
def label(i):
    (a,b),s=L[i]
    return ("-" if s else "+")+f"{a}.{b}"
def verify(t,R,S):
    T,ch=t
    assert all(R>>i&1 for i in T)
    W=S&~(B[T[0]]|B[T[1]]|B[T[2]])
    assert not(W&R) and list(bits(W))==[j for j,_ in ch]
    for j,sub in ch: verify(sub,R|1<<j,S&allow[j])
verify(best,F,U)
print("verified tree nodes, depth",size(best),depth(best))
def show(t,prefix):
    T,ch=t
    print(prefix,",".join(map(label,T)), "witnesses:",",".join(label(j) for j,_ in ch) or "NONE")
    for j,z in ch: show(z,prefix+" "+label(j))
if size(best)<=100: show(best,"root")
else:
    print("leaf depth histogram")
    def leaves(t,d):
        if not t[1]: yield d
        for j,z in t[1]: yield from leaves(z,d+1)
    print(sorted(Counter(leaves(best,0)).items()))
```
