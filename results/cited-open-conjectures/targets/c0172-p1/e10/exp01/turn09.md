```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random
import networkx as nx
from pysat.solvers import Glucose3

# Test whether two or three high stars can block a fillable core in an
# arbitrary polygon dissection whose cells are triangles or centered wheels.
# Each triangular sector can independently contain a degree-three guard.
# Prove non-blockage if one unrestricted map satisfies *all* stars.
def cap(m):
    return 15 if m.bit_count() >= 3 else m

@cache
def levels(c):
    return (1 << c, *((1 << c) | (1 << i) for i in range(4) if i != c), 15)

@cache
def entry(x,y,l,r):
    order = [x] if x == y else [x,y]
    order += [i for i in range(4) if i not in order]
    def rel(m):
        return sum(1 << j for j,c in enumerate(order) if m & (1 << c))
    d = int(x != y)
    return 25*d + 5*levels(d).index(rel(l)) + levels(0).index(rel(r))

@cache
def down(x,y,l,r):
    return sum(1 << entry(x,y,p,q) for p,q in product(levels(y),levels(x))
               if p & l == p and q & r == q)

@cache
def options(A,x,y):
    ps = [(l,r) for l,r in product(levels(y),levels(x)) if A >> entry(x,y,l,r) & 1]
    return tuple((l,r) for l,r in ps if not any((l,r)!=(p,q) and
                 l & p == l and r & q == r for p,q in ps))

DIFF = ((1 << 25)-1) << 25
LEAF = down(0,0,1,1) | down(0,1,2,1)

@cache
def triangle(A,B,need,g):
    if g:
        return DIFF if A & DIFF and B & DIFF else 0
    H = 0
    for y,z in product((0,1),range(4)):
        for l,p in options(A,0,z):
            for q,r in options(B,z,y):
                if (p|q).bit_count() >= need:
                    H |= down(0,y,cap(l|(1<<y)),cap(r|1))
    return H

def triangle_types():
    states = {(1,1):{LEAF:None}}
    while True:
        old = [(a,b,A,t) for (a,b),D in states.items() for A,t in D.items()]
        changed = False
        for a,b,A,l in old:
            for c,d,B,r in old:
                for g in (False,True):
                    key = (min(3,a+1+g),min(3,d+1+g))
                    H = triangle(A,B,min(3,b+c+g),g)
                    D = states.setdefault(key,{})
                    if any(h & H == h for h in D):
                        continue
                    for h in tuple(D):
                        if H & h == H:
                            del D[h]
                    D[H] = (l,r,g)
                    changed = True
        if not changed:
            return [(a,b,A,t) for (a,b),D in sorted(states.items()) for A,t in D.items()]

types = triangle_types()
assert len(types)==5 and any((a,b,A)==(3,3,DIFF) for a,b,A,t in types)
print("triangle alphabet (clipped endpoint degrees, table)",
      [(a,b,hex(A)) for a,b,A,t in types],flush=True)

# A wheel cell consists of a child-decorated path p0,...,pr, one hub h,
# and the closing edge pr-p0; r>=2. Seek the stronger certificate with
# terminal colors 0,1 and three colors seen at both. A configuration stores
# hub color, last path color, its incoming mask (15 = already satisfied),
# and whether the hub already sees a third color beyond the two terminals.
def code(h,x,m,z):
    return ((16*h + 0)*32 + 32*x + 2*m + int(z))

def decode(i):
    return i//512, (i//32)%16, (i//2)%16, bool(i&1)

def indices(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z-=b

alphabet = tuple(product(range(len(types)),(False,True)))

@cache
def sector(j,g,h,x,y):
    ps = options(types[j][2],x,y)
    if g:
        return ((15,15),) if ps and len({h,x,y})==3 else ()
    return ps

@cache
def start(sym,closing_guard):
    j,g = sym
    R = 0
    for h,y in product(range(4),repeat=2):
        if closing_guard and h in (0,1):
            continue
        for l,r in sector(j,g,h,0,y):
            if closing_guard or (l|(1<<h)|2).bit_count()>=3:
                R |= 1 << code(h,y,cap(r|(1<<h)),closing_guard or g or y>=2)
    return R

@cache
def move(i,sym):
    h,x,m,z = decode(i)
    j,g = sym
    R = 0
    for y in range(4):
        for l,r in sector(j,g,h,x,y):
            if (m|l).bit_count()>=3:
                R |= 1 << code(h,y,cap(r|(1<<h)),z or g or y>=2)
    return R

@cache
def step(R,sym):
    S = 0
    for i in indices(R):
        S |= move(i,sym)
    return S

def finish(R,closing_guard):
    return any(x==1 and z and (closing_guard or (m|1).bit_count()>=3)
               for h,x,m,z in map(decode,indices(R)))

def build(word,gclosing):
    r = len(word)
    h = r+1
    fresh = r+2
    faces = []
    def new():
        nonlocal fresh
        x=fresh
        fresh+=1
        return x
    def face(a,b,c,g):
        if g:
            w=new()
            faces.extend(((a,b,w),(b,c,w),(c,a,w)))
        else:
            faces.append((a,b,c))
    def child(t,x,y):
        if t is None:
            return (x,)
        l,r,g=t
        z=new()
        face(x,y,z,g)
        return child(l,x,z)+child(r,z,y)
    outer=()
    for i,(j,g) in enumerate(word):
        face(i+1,i,h,g)
        outer+=child(types[j][3],i,i+1)
    face(0,r,h,gclosing)
    faces=[outer+(r,),*faces]
    darts=Counter((f[i-1],v) for f in faces for i,v in enumerate(f))
    G=nx.Graph()
    G.add_edges_from(darts)
    assert all(x!=y and c==darts[y,x]==1 for (x,y),c in darts.items())
    assert nx.is_connected(G) and len(G)-G.number_of_edges()+len(faces)==2
    assert len(set(faces[0]))==len(faces[0])
    assert all(len(set(f))==len(f)==3 for f in faces[1:])
    for v in G:
        rot={f[i-1]:f[(i+1)%len(f)] for f in faces for i,x in enumerate(f) if x==v}
        x=next(iter(G[v]))
        seen=set()
        while x not in seen:
            seen.add(x)
            x=rot[x]
        assert seen==set(G[v])
    return G,faces

def direct(word,gclosing):
    G,F=build(word,gclosing)
    var=lambda v,c:1+4*v+c
    with Glucose3() as sat:
        for v in G:
            sat.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sat.add_clause([-var(v,a),-var(v,b)])
            for C in combinations(range(4),min(3,G.degree(v))-1):
                sat.add_clause([var(w,c) for w in G[v] for c in range(4) if c not in C])
        fixed=sat.solve(assumptions=[var(0,0),var(len(word),1)])
        if not fixed and not sat.solve():
            print("COUNTEREXAMPLE faces_outer_first",F,"unrestricted_valid_maps",0,flush=True)
        return fixed

def antichain_add(D,R,word):
    if any((H&R)==H for H in D):
        return False
    for H in list(D):
        if H&R==R:
            del D[H]
    D[R]=word
    return True

def wheel_closure(cg):
    current={}
    checks=0
    for a,b in product(alphabet,repeat=2):
        R=step(start(a,cg),b)
        if not finish(R,cg):
            print("length-two wheel below DIFF",a,b,cg,"direct",direct((a,b),cg))
            return False
        antichain_add(current,R,(a,b))
        checks+=1
    rounds=0
    while True:
        rounds+=1
        changed=False
        for R,word in list(current.items()):
            for sym in alphabet:
                S=step(R,sym)
                checks+=1
                if not finish(S,cg):
                    print("wheel below DIFF",word+(sym,),cg,"direct",direct(word+(sym,),cg))
                    return False
                changed |= antichain_add(current,S,word+(sym,))
        if not changed:
            break
    # Verify the finite induction certificate directly, without word search:
    # every two-edge start dominates a retained table; every successor does
    # too; and every retained table passes the terminal/hub requirements.
    covers=lambda R:any((H&R)==H for H in current)
    assert all(covers(step(start(a,cg),b)) for a,b in product(alphabet,repeat=2))
    assert all(finish(R,cg) and all(covers(step(R,sym)) for sym in alphabet) for R in current)
    print("wheel closing_guard",cg,"retained_tables",len(current),"rounds",rounds,
          "transitions_checked",checks,"minimal_reachable_configuration_counts",
          sorted(R.bit_count() for R in current),
          "representative_words",list(current.values()),flush=True)
    return True

rng=Random(1404)
checks=0
for cg in (False,True):
    for word in list(product(alphabet,repeat=2))+[
            tuple(rng.choice(alphabet) for _ in range(r)) for r in range(3,9) for _ in range(16)]:
        R=start(word[0],cg)
        for sym in word[1:]:
            R=step(R,sym)
        assert finish(R,cg)==direct(word,cg)
        checks+=1
print("independent_final_graph_SAT_checks_with_fixed_distinct_endpoints",checks,flush=True)
if all(wheel_closure(cg) for cg in (False,True)):
    print("Arbitrary triangle/wheel polygon dissections with independently guarded sectors:",
          "every wheel root dominates the existing (3,3) DIFF table.",
          "By cell-tree induction all stars are jointly satisfiable at arbitrary order.",flush=True)
```
