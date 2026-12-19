```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter

# Interface for a non-bare piece rooted at edge xy: for any distinct
# colors x,y,t, both endpoints see at least two colors other than t.
# Only these endpoints may still need help from the parent piece.
def supported(mask,t):
    return (mask & ~(1<<t)).bit_count() >= 2

def options(x,y,t,nonbare):
    if not nonbare:
        return [(1<<y,1<<x)]
    return [(a,b) for a in range(16) for b in range(16)
            if a & (1<<y) and b & (1<<x) and supported(a,t) and supported(b,t)]

triangle_checks = 0
for x,y,t in permutations(range(4),3):
    z = 6-x-y-t
    for l,r,marked in product(range(2),repeat=3):
        center = (1<<t) if marked else 0
        # Child xz excludes color y, child zy excludes color x.
        for (X,L),(R,Y) in product(options(x,z,y,l),options(z,y,x,r)):
            assert supported(X | (1<<y) | center,t)
            assert supported(Y | (1<<x) | center,t)
            assert (L | R | center).bit_count() >= (3 if l or r or marked else 2)
            if marked:
                assert len({x,y,z}) == 3
            triangle_checks += 1
print("triangle joins checked against all allowed child mask pairs:",triangle_checks,flush=True)

# For wheel rim colors distinct from the hub, each active edge requires
# different endpoint colors. At an inactive-inactive junction the two
# neighbors on the rim must have different colors. Root edge can be made
# active when its endpoints only need the root support condition.
local = Counter()
for a,b,c,d in product(range(2),repeat=4):
    left = b + int(not (a or b))
    right = c + int(not (c or d))
    assert left<=1 and right<=1
    local[left+right]+=1
print("rim degree upper bounds over the 16 local activity patterns:",sorted(local.items()))

@lru_cache(None)
def rim(k,M):
    A = [set() for _ in range(k)]
    def neq(i,j):
        i,j=i%k,j%k
        assert i!=j
        A[i].add(j)
        A[j].add(i)
    for i in range(k):
        if M>>i & 1:
            neq(i,i+1)
        if not ((M>>((i-1)%k) | M>>i) & 1):
            neq(i-1,i+1)
    assert max(map(len,A))<=2
    c = [-1]*k
    for i in range(k):
        c[i]=min(set(range(3))-{c[j] for j in A[i]})
    for new in sorted(set(range(3))-set(c)):
        j=next(i for i in range(k) if c.count(c[i])>1)
        c[j]=new
    assert len(set(c))==3 and all(c[i]!=c[j] for i in range(k) for j in A[i])
    return tuple(c)

rim_checks = 0
for k in range(3,15):
    for M in range(1<<k):
        c=rim(k,M)
        for i in range(k):
            if (M>>i)&1:
                assert c[i]!=c[(i+1)%k]
            if not ((M>>((i-1)%k) | M>>i) & 1):
                assert len({3,c[i-1],c[(i+1)%k]})==3
        rim_checks+=1
print("whole rim constraint graphs checked, lengths 3..14:",rim_checks,flush=True)

# Independently build expanded disks. Blocks are bare, triangles, or wheels;
# they are glued along a boundary edge, not at their hubs.
def check_disk(root):
    N,C=[],[]
    def vertex(c):
        N.append(set())
        C.append(c)
        return len(C)-1
    def edge(a,b):
        assert a!=b
        N[a].add(b)
        N[b].add(a)
    def face(a,b,c,marked):
        edge(a,b); edge(b,c); edge(c,a)
        if marked:
            S={C[a],C[b],C[c]}
            assert len(S)==3
            w=vertex(6-sum(S))
            for v in (a,b,c): edge(w,v)
    def put(piece,x=None,y=None,t=None):
        if piece is None: return
        typ,marks,children=piece
        if typ=='T':
            z=vertex(6-C[x]-C[y]-t)
            face(x,y,z,marks)
            put(children[0],x,z,C[y])
            put(children[1],z,y,C[x])
        else:
            k=len(children)
            active=marks|sum(1<<i for i,p in enumerate(children) if p is not None)
            if x is None:
                H=0
                cyc=[vertex(c+1) for c in rim(k,active)]
            else:
                assert children[0] is None
                H=6-C[x]-C[y]-t
                template=rim(k,active|1)
                rename={template[0]:C[x],template[1]:C[y]}
                rename[(set(range(3))-rename.keys()).pop()]=t
                cyc=[x,y]+[vertex(rename[c]) for c in template[2:]]
            h=vertex(H)
            for i,v in enumerate(cyc):
                w=cyc[(i+1)%k]
                face(h,v,w,(marks>>i)&1)
                put(children[i],v,w,H)
    put(root)
    assert all(len({C[w] for w in q})>=min(3,len(q)) for q in N)
    return len(N)

graphs=max_order=0
for k in range(3,8):
    for M in range(1<<k):
        for P in range(1<<k):
            children=[]
            for i in range(k):
                tri=('T',(M>>i)&1,(None,None))
                child=(('W',(M+i)%8,(None,tri,None)) if i%2==0 else
                       ('T',(M+i)%2,(None,('W',(P+i)%16,(None,)*4))))
                children.append(child if (P>>i)&1 else None)
            max_order=max(max_order,check_disk(('W',M,children)))
            graphs+=1
print("expanded mixed-block instances checked on original open neighborhoods:",
      graphs,"largest expanded order:",max_order,flush=True)
```
