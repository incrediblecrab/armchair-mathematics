```python
from collections import Counter

# Coroot units: s0(X,Y)=(1-X,Y), s1(X,Y)=(Y,X), s2(X,Y)=(X,-Y).
# A group element is (X,Y,a,b): translation and two signed basis columns.
N = 12
radius = 6*N + 4
step = {1:(1,0), -1:(-1,0), 2:(0,1), -2:(0,-1)}

def right_moves(g):
    X,Y,a,b = g
    dx,dy = step[a]
    return ((X+dx,Y+dy,-a,b), (X,Y,b,a), (X,Y,a,-b))

identity = (0,0,1,2)
elements = [identity]
index = {identity:0}
length = [0]
parent = [(-1,-1)]
right = []
for i,g in enumerate(elements):
    if length[i] == radius:
        break
    row = []
    for s,h in enumerate(right_moves(g)):
        j = index.get(h)
        if j is None:
            j = len(elements)
            index[h] = j
            elements.append(h)
            length.append(length[i]+1)
            parent.append((i,s))
        row.append(j)
    right.append(row)

def word(i):
    out = []
    while i:
        i,s = parent[i]
        out.append(s)
    return out[::-1]

# Strong exchange: all single-letter deletions of one reduced word give
# exactly the downward reflection neighbors, including noncovers.
down = [()]
covers = [()]
for i in range(1,len(elements)):
    h,s = parent[i]
    ds = (h, *(right[j][s] for j in down[h]))
    assert len(set(ds)) == length[i] and all(length[j]<length[i] for j in ds)
    down.append(ds)
    covers.append(tuple(j for j in ds if length[j]+1 == length[i]))

def formula(A,B,p,r,rounded):
    S = A+B
    def chord(t):
        H = min(S,2*A-t)
        return H - ((H-t)%2 if rounded else 0)
    return (2*min(A,S-r) + 2*min(A,S-p) + chord(p-r) + chord(p+r)
            - 4*A - 2*B)

stats = Counter()
loss = Counter()
examples = []
for A in range(N+1):
    for B in range(A+1):
        S = A+B
        U = index[-A,-B,-1,-2]   # w0 t_(A,B), with w0=-Id
        L = length[U]
        assert L == 4*A+2*B+4
        I = {0}
        for s in word(U):
            I.update([right[i][s] for i in I])
        degree = {i:length[i] for i in I}
        for i in I:
            for j in down[i]:
                degree[j] += 1
        q = {i:d-L for i,d in degree.items()}

        polygon = {(X,Y) for X in range(-A,A+1) for Y in range(-A,A+1)
                   if abs(X)+abs(Y)<=S}
        assert {elements[i][:2] for i in I} == polygon
        assert len(I) == 8*len(polygon)
        pointq = {}
        for i in I:
            X,Y = elements[i][:2]
            assert pointq.setdefault((X,Y),q[i]) == q[i]
        for (X,Y),v in pointq.items():
            p,r = sorted((abs(X),abs(Y)),reverse=True)
            assert v == formula(A,B,p,r,True), (A,B,X,Y,v)
            unrounded = formula(A,B,p,r,False)
            loss[unrounded-v] += 1
            assert v >= 0 and v%2 == 0 and 0 <= unrounded-v <= 2
            if B == 0:
                assert v == 4*((A-p-r)//2)
            elif B == A:
                assert v == 2*(A-p)
            else:
                assert (v==0) == (p==A or p+r==S), (A,B,X,Y,v)
        if 0 < B < A:
            interior = [v for (X,Y),v in pointq.items()
                        if max(abs(X),abs(Y))<A and abs(X)+abs(Y)<S]
            assert min(interior) == pointq[A-1,B] == 2
            assert formula(A,B,A-1,B,False) == 3
            assert max(pointq.values()) == pointq[S%2,0] == 2*A

        # Independently test positivity anywhere above each full-flag base
        # and distinguish direct detection from detection only along a path.
        positive = {i for i in I if q[i]>0}
        above = {i:i for i in positive}
        direct = set()
        for i in sorted(I,reverse=True):  # BFS indices increase with length
            if i in positive:
                direct.update(down[i])
            if i in above:
                for j in covers[i]:
                    above.setdefault(j,above[i])
        hidden = set(above)-positive
        failures = hidden-direct
        if failures:
            x = min(failures)
            print("CANDIDATE", (A,B), "U,x,z words", word(U),word(x),word(above[x]),
                  "q(x),q(z)", q[x],q[above[x]], "whole upward star",
                  [(word(i),q[i]) for i in I if x in down[i]])
        stats.update(tops=1, full_vertices=len(I), cosets=len(pointq),
                     zero_cosets=sum(v==0 for v in pointq.values()),
                     positive_cosets=sum(v>0 for v in pointq.values()),
                     zero_full_vertices=len(I)-len(positive),
                     zero_full_with_positive_above=len(hidden),
                     lookup_failures=len(failures))
        if A==N and B in (0,1,N//2,N-1,N):
            examples.append(((A,B),L,sorted(Counter(pointq.values()).items())))

print("A bound", N, "counts", dict(stats))
print("unrounded minus exact defect, coset counts", sorted(loss.items()))
print("sample (top, full length, coset defect histogram)", *examples, sep="\n")
```
