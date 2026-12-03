```python
from itertools import permutations, product, combinations
from functools import cache
from collections import Counter, deque

# Independent local enumeration: one bit per actual assignment of colors
# to the non-column vertices of a cell. No properness constraints.
C = range(4)
P = list(permutations(C))
I = tuple(C)
cells = [(d,k,g) for d in range(2) for k in range(3)
         for g in range(1 << (k+2))]

@cache
def assignments(n):
    N = 4**n
    return (1 << N)-1, [
        [sum(1 << j for j in range(N) if ((j >> (2*i)) & 3) == c)
         for c in C] for i in range(n)]

def graph(d,k,g):
    path = (0,*range(4,4+k),2)
    faces = [((1,3)[d],u,v) for u,v in zip(path,path[1:])]
    faces += [(1,3,(2,0)[d])]
    a = [set() for _ in range(4+k+g.bit_count())]
    h = 4+k
    for j,f in enumerate(faces):
        vertices = f
        if g & (1<<j):
            vertices += (h,)
            h += 1
        for u,v in combinations(vertices,2):
            a[u].add(v)
            a[v].add(u)
    return a

def weaker(a,b):
    return a == 0 or a == b or b == 4

def completes(a,b):
    return 4 in (a,b) or (a != b and min(a,b)>0)

O = list(product(range(5),range(2),range(5),range(2)))
def dominates(y,x):
    return (weaker(x[0],y[0]) and x[1]<=y[1] and
            weaker(x[2],y[2]) and x[3]<=y[3])
larger = [sum(1<<j for j,y in enumerate(O) if x!=y and dominates(y,x)) for x in O]

def get_options(a,row,R):
    U,free = assignments(len(a)-4)
    colors = [[U if c==v else 0 for c in C] for v in (row,1,R[row],R[1])] + free
    saw = []
    for adj in a:
        observed = [0]*4
        for j in adj:
            for c in C:
                observed[c] |= colors[j][c]
        saw.append(observed)
    valid = U
    for v in range(4,len(a)):
        ok = 0
        for cs in combinations(C,min(3,len(a[v]))):
            m = U
            for c in cs:
                m &= saw[v][c]
            ok |= m
        valid &= ok
    if not valid:
        return ()
    def profiles(v,T):
        a,b,d = (saw[v][T[i]] for i in (0,2,3))
        two = (a&b)|(a&d)|(b&d)
        return (U & ~(a|b|d),a & ~two,b & ~two,d & ~two,two)
    s,t = profiles(0,I),profiles(2,R)
    m = saw[1][1] | saw[1][3]
    n = saw[3][R[1]] | saw[3][R[3]]
    support = sum(1<<i for i,(x,y,z,w) in enumerate(O)
                  if valid & s[x] & (m if y else ~m) & t[z] & (n if w else ~n))
    return tuple(i for i in range(len(O)) if support>>i&1 and not support&larger[i])

H = {}
for cell in cells:
    a = graph(*cell)
    for row in (0,2):
        H[cell,row] = [get_options(a,row,R) for R in P]

states = list(product(range(5),range(2),range(5)))
S = len(states)
full = (1<<S)-1
def bitset(pred):
    return sum(1<<i for i,s in enumerate(states) if pred(*s))
@cache
def down(x,m,z):
    return bitset(lambda a,b,c: weaker(a,x) and b<=m and weaker(c,z))
@cache
def depart(x,m,z):
    return bitset(lambda a,b,c: completes(a,x) and (b or m) and completes(c,z))

@cache
def pair(i,j):
    x,m,r,b = O[i]
    z,n,t,c = O[j]
    inp = depart(x,m|n,z)
    out = down(r,b|c,t)
    return sum(out << (S*h) for h in range(S) if inp>>h&1)

@cache
def join(A,B):
    r = 0
    for i in A:
        for j in B:
            r |= pair(i,j)
    return r

counts = Counter()
for top,bot in product(cells,repeat=2):
    r = 0
    for a,b in zip(H[top,0],H[bot,2]):
        r |= join(a,b)
    counts[r] += 1

caps = [(1,0,1),(0,1,0),(2,0,2),(3,1,3)]
start = end = 0
for c in caps:
    start |= down(*c)
    end |= depart(*c)

@cache
def rows(r):
    return tuple((r>>(S*i))&full for i in range(S))
@cache
def step(X,r):
    Y = 0
    rr = rows(r)
    for i in range(S):
        if X>>i&1:
            Y |= rr[i]
    return Y

minimal = []
for r in sorted(counts,key=int.bit_count):
    if all(q & ~r for q in minimal):
        minimal.append(r)

print("tile count, distinct, minimal:",sum(counts.values()),len(counts),len(minimal))
print("start, end:",hex(start),hex(end))

# Allow a different invariant after the first tile than before it.
def common(X):
    Y = full
    for r in minimal:
        Y &= step(X,r)
    return Y

K = common(start)
trace = []
while True:
    trace.append((K.bit_count(),(K&end).bit_count()))
    J = K & common(K)
    if J==K:
        break
    K = J
print("post-first-tile common invariant trace:",trace)
if K&end:
    for i in sorted(range(S), key=lambda i: down(*states[i]).bit_count()):
        J = K & ~(1<<i)
        if J&end and not (J & ~common(J)):
            K = J
    print("common certificate:",[states[i] for i in range(S) if K>>i&1])

# A second certificate: a small collection of supports closed under
# arbitrary tiles, with exhaustive transition counts for all actual tiles.
Q = deque([start])
seen = {start}
while Q:
    X = Q.popleft()
    for r in minimal:
        Y = step(X,r)
        assert Y & end
        if Y not in seen:
            seen.add(Y)
            Q.append(Y)
cores = []
for X in sorted(seen,key=lambda x:(x.bit_count(),x)):
    if all(Y & ~X for Y in cores):
        cores.append(X)
print("reachable under minimal tiles:",len(seen),"inclusion-minimal supports:",len(cores))
print("core ID, support(hex), maximal profiles, accepting profiles(count), destination multiplicities")
for j,X in enumerate(cores):
    dest = [0]*len(cores)
    for r,n in counts.items():
        Y = step(X,r)
        h = next(i for i,B in enumerate(cores) if not B & ~Y)
        dest[h] += n
    maximal = [s for i,s in enumerate(states) if X>>i&1 and not any(
        i!=k and X>>k&1 and down(*t)>>i&1 for k,t in enumerate(states))]
    print(j,hex(X),maximal,(X&end).bit_count(),dest)
```

