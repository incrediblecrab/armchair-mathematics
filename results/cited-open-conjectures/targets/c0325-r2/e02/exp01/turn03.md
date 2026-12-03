```python
from itertools import combinations, product
from collections import Counter
from functools import reduce

# Reproducible four-direction seeds: each offset set is any nonempty
# subset of {-2,-1,0,1,2}. Also test the paper's seven-plane non-Fano seed.
D = tuple(range(-2,3))
opts = [tuple(x for j,x in enumerate(D) if s>>j&1) for s in range(1,32)]
grid = list(product(D, repeat=2))
def mask(it): return sum(1<<i for i in it)
def ids(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def ambient(A):
    # All chambers via complete flags: first a ray on a rank-two
    # intersection, then a perturbation within a plane, then off the plane.
    T=set(); L=set()
    for i,a in enumerate(A):
        for j,b in enumerate(A):
            if i==j: continue
            d=cross(a,b); e=cross(d,a)
            x=[dot(d,v) for v in A]; y=[dot(e,v) for v in A]
            L.add(mask(k for k,u in enumerate(x) if not u))
            for s,t in product((-1,1),repeat=2):
                m=mask(k for k in range(len(A)) if (s*x[k] or t*y[k])<0)
                T.update((m,m|(1<<i)))
    assert len(T)==2+2*sum(f.bit_count()-1 for f in L)
    return T,L

def colorings(E,h,L):
    hb=1<<h
    adj={i:[] for i in ids(E^hb)}; higher=[]
    for f in L:
        if f&hb:
            vv=list(ids(f^hb)); edges=((vv[0],j,0) for j in vv[1:])
        elif f.bit_count()==2:
            i,j=ids(f); edges=[(i,j,1)]
        else:
            higher.append(f); continue
        for i,j,z in edges: adj[i].append((j,z)); adj[j].append((i,z))
    seen={}; pieces=[]
    for i in adj:
        if i in seen: continue
        seen[i]=0; todo=[i]; pair=[0,0]
        for j in todo:
            c=seen[j]; pair[c]|=1<<j
            for k,z in adj[j]:
                if k not in seen: seen[k]=c^z; todo.append(k)
                elif seen[k]!=(c^z): return
        pieces.append(pair)
    for tail in product((0,1),repeat=len(pieces)-1):
        a=sum(p[c] for p,c in zip(pieces,(0,)+tail)); b=E^hb^a
        if a and b and all(min((f&a).bit_count(),(f&b).bit_count())==1 for f in higher):
            yield a,b

def join_test(T,B,E):
    M={t^B for t in T}
    for u in {x|y for x,y in combinations(M,2)}-M:
        c=reduce(int.__and__,(z for z in M if z&u==u),E)
        if c not in M: return False
    return True

profile=Counter(); counts=Counter(); survivors=[]; examples={}
def test(tag,A,E,T0,L0,description):
    T=sorted({t&E for t in T0}); L={f&E for f in L0 if (f&E).bit_count()>=2}
    assert len(T)==2+2*sum(f.bit_count()-1 for f in L)
    cache={}; counts[tag,"seeds"]+=1
    def lattice(B):
        b=min(B,E^B)
        if b not in cache: cache[b]=join_test(T,b,E)
        return cache[b]
    found=False
    for h in ids(E):
        pp=list(colorings(E,h,L))
        if not pp: continue
        found=True; counts[tag,"pairs"]+=1
        shapes={tuple(sorted((a.bit_count(),b.bit_count()))) for a,b in pp}
        assert len(shapes)==1
        a,b=shapes.pop()
        Q=tuple(min(d,a)-max(0,d-b)+1 for d in range(a+b+1))
        side=[t for t in T if not t>>h&1]
        assert len(side)==(a+1)*(b+1)
        match=[]; joint=[]
        for B in side:
            hist=[0]*len(Q)
            for t in side: hist[(t^B).bit_count()]+=1
            if tuple(hist)!=Q: continue
            match.append(B)
            # Consequence of the leading term of Q: h alone is a separation mask.
            assert B^(1<<h) in T and B^(E^(1<<h)) in side
            if lattice(B): joint.append(B)
        profile[tag,len(match),len(joint)]+=1
        if joint and tag not in examples:
            examples[tag]=(description,h,tuple(tuple(ids(f)) for f in pp[0]),Q,len(T),joint)
        if not joint:
            survivors.append((tag,description,h,pp[0],match,[B for B in side if lattice(B)]))
    assert found

rect=[mask(i for i,(x,y) in enumerate(grid) if x in xs and y in ys)
      for xs,ys in product(opts,repeat=2)]
pairs=list(product(opts,repeat=2))
for q in (2,3,4,5):
    A=[(0,0,1)]+[(u,v,-x) for u,v in ((1,0),(0,1),(1,1),(1,q)) for x in D]
    T0,L0=ambient(A)
    # A vertex of two reds must lie on exactly one blue, and conversely.
    # This is necessary and sufficient for the advertised coloring with h=z.
    red_at_blue=[]
    for xs,ys in pairs:
        red_at_blue.append(mask(i for i,(c,d) in enumerate(grid)
             if (((q*c-d)%(q-1)==0 and (q*c-d)//(q-1) in xs)
                 != ((d-c)%(q-1)==0 and (d-c)//(q-1) in ys))))
    blue_at_red=[mask(i for i,(x,y) in enumerate(grid)
                      if ((x+y in cs)!=(x+q*y in ds))) for cs,ds in pairs]
    for i,(xs,ys) in enumerate(pairs):
        r=rect[i]; allowed=red_at_blue[i]
        for j,(cs,ds) in enumerate(pairs):
            if r&~blue_at_red[j] or rect[j]&~allowed: continue
            desc=(q,xs,ys,cs,ds)
            E=1|mask(1+k*5+D.index(x) for k,off in enumerate(desc[1:]) for x in off)
            test("grid",A,E,T0,L0,desc)
            counts[q,"seeds"]+=1
    print("q, labeled tuples, nice in advertised coloring:",q,31**4,counts[q,"seeds"],flush=True)

A=[(1,0,0),(1,-1,0),(1,1,0),(1,0,-1),(1,0,1),(0,1,-1),(0,1,1)]
T0,L0=ambient(A)
test("non-Fano",A,127,T0,L0,tuple(A))
print("seed and distinguished-pair counts:",dict(counts))
print("(catalogue,U=Q bases,joint bases) on one side -> pairs:",sorted(profile.items()))
print("examples (description,h,other blocks,Q,regions,joint base masks):",examples)
print("surviving distinguished pairs:",len(survivors))
for row in survivors[:20]: print(row)
```
