```python
from collections import Counter, deque
from itertools import permutations
from math import gcd

arrays = [
    (252,(5,4,4,3,3,2,2,1,1),(1,1,2,2,3,3,4,4,5)),
    (32,(5,4,3,2,1),(1,2,3,4,5)),
    (192,(6,5,4,4,4,2),(1,2,2,2,4,6)),
    (96,(6,5,4,4,2,1),(1,2,2,4,5,6)),
    (64,(6,5,4,3,2,1),(1,2,3,4,5,6)),
    (660,(7,6,4,4,3,1,1,1),(1,1,1,3,4,4,6,7)),
    (100,(7,6,6,1,1),(1,1,6,6,7)),
    (128,(7,6,5,4,3,2,1),(1,2,3,4,5,6,7)),
    (240,(8,7,6,6,2,2),(1,2,2,6,6,8)),
    (56,(9,8,5,4,1),(1,4,5,8,9)),
    (243,(10,8,6,4,2),(1,2,3,4,5)),
    (112,(10,9,4,2,1),(1,2,4,9,10)),
    (112,(10,9,8,2,1),(1,2,8,9,10)),
    (180,(12,11,9,6,3,1),(1,3,6,9,11,12)),
]

# A face cycle is a primitive cyclically nonbacktracking dart walk.
# Its reverse is another such walk through the oppositely oriented darts,
# distinct from the face walks since the vertex rotation has order > 2.
for n,b,c in arrays:
    k=b[0]; D=n*k; d=len(b)
    fg={}
    for f in range(3,D+1):
        if D%f: continue
        chi=n-D//2+D//f
        if chi%2==0 and 2<=1-chi//2<=101:
            fg[f]=1-chi//2
    b=b+(0,); c=(0,)+c
    a=[k-bi-ci for bi,ci in zip(b,c)]
    def act(v):
        return [a[i]*v[i]+(b[i]*v[i+1] if i<d else 0)+(c[i]*v[i-1] if i else 0)
                for i in range(d+1)]
    # From det(I-zH)=(1-z²)^(E-n) det(I-zA+(k-1)z² I),
    # and (p(A))_xx=(p(B))_00 for the layer matrix B.
    prev=[2]+[0]*d
    cur=act([1]+[0]*d)
    trace=[None]
    for j in range(1,max(fg)+1):
        trace.append(n*cur[0]+(D//2-n)*(1+(-1)**j))
        prev,cur=cur,[x-(k-1)*y for x,y in zip(act(cur),prev)]
    prim=trace[:]
    for j in range(1,len(trace)):
        assert prim[j]>=0 and prim[j]%j==0
        for t in range(2*j,len(trace),j):
            prim[t]-=prim[j]
    keep={f:g for f,g in fg.items() if prim[f]>=2*D and (f!=3 or a[1]>=2)}
    print("n,k,b1,b2; Euler face lengths; surviving (face length,genus):",
          (n,k,b[1],b[2]),sorted(fg),sorted(keep.items()))

# Exhaust the map realizations on the three cube graphs in the array screen.
# Aut(Q_k)=F_2^k : S_k. Normalize the base dart to 0 -> e_0 and the
# vertex rotation r to the coordinate k-cycle. Its dart reverser must
# then be l=(e_0,p), p an involution (or identity) fixing coordinate 0.
def cube_maps(k):
    I=tuple(range(k))
    refl=tuple((-j)%k for j in I)
    r=(0,I[1:]+I[:1])
    def mult(A,B):
        v,p=A; w,q=B
        while w:
            bit=w&-w
            v ^= 1<<p[bit.bit_length()-1]
            w-=bit
        return v,tuple(p[j] for j in q)
    def order(A):
        z=A; t=1
        while z!=(0,I):
            z=mult(z,A); t+=1
        return t
    cnt=Counter()
    marked=[]
    for tail in permutations(range(1,k)):
        p=(0,)+tail
        if any(p[p[j]]!=j for j in I): continue
        cnt["involutory choices including identity"]+=1
        l=(1,p)
        # A collision on the image of the base dart rejects non-regularity
        # immediately. Otherwise the traversal explicitly gives all darts.
        rep={(0,0):(0,I)}; q=deque([(0,I)])
        regular=True
        while q and regular:
            z=q.popleft()
            for s in (r,l):
                h=mult(z,s); dart=(h[0],h[1][0])
                if dart not in rep:
                    rep[dart]=h; q.append(h)
                elif rep[dart]!=h:
                    regular=False; break
        if not regular: continue
        assert len(rep)==k*2**k
        cnt["regular on darts"]+=1
        f=order(mult(r,l))
        chi=2**k-len(rep)//2+len(rep)//f
        assert len(rep)%f==chi%2==0
        g=1-chi//2
        if not 2<=g<=101: continue
        cnt["within genus range"]+=1
        # Any map reflection can be normalized to fix the base dart.
        # Its coordinate permutation then fixes 0 and conjugates r to its
        # inverse, forcing refl. It must conjugate l to l, and this suffices.
        if all(refl[p[j]]==p[refl[j]] for j in I):
            cnt["reflexible"]+=1
            continue
        cnt["chiral"]+=1
        # Reconstruct vertices as right r-orbits and adjacency by right l.
        vert={}
        for h in rep.values():
            if h in vert: continue
            z=h
            for _ in I:
                assert z not in vert
                vert[z]=h[0]; z=mult(z,r)
            assert z==h
        adj=[[] for _ in range(2**k)]
        for h,v in vert.items():
            adj[v].append(vert[mult(h,l)])
        assert all(len(set(N))==k and v not in N for v,N in enumerate(adj))
        dist={0:0}; q=deque([0])
        while q:
            v=q.popleft()
            for w in adj[v]:
                if w not in dist: dist[w]=dist[v]+1; q.append(w)
        assert len(dist)==2**k and max(dist.values())==k
        for v,N in enumerate(adj):
            i=dist[v]
            assert (sum(dist[w]==i-1 for w in N),sum(dist[w]==i+1 for w in N))==(i,k-i)
        marked.append((g,f,p))
    print("Q",k,"counts",dict(cnt),"chiral (genus,face length) counts",
          sorted(Counter((g,f) for g,f,p in marked).items()))
    if marked: print("explicit representative (g,f,p in image notation)", min(marked))

for k in (5,6,7):
    cube_maps(k)
```
