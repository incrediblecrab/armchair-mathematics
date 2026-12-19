```python
from collections import Counter, deque
from itertools import permutations
import networkx as nx

# Colors are bit positions 0,...,10; every vertex receives five.
ALL = (1 << 11) - 1
def mask(xs):
    return sum(1 << x for x in xs)

def bits(s):
    return [1 << i for i in range(11) if s >> i & 1]

def common(s, t):
    free = bits(ALL & ~(s | t))
    assert len(free) >= 5
    return sum(free[:5])

def moves(s):
    a, b = bits(s)[:2]
    p, q = bits(ALL ^ s)[:2]
    return s ^ a ^ p, s ^ b ^ q, s ^ a ^ b ^ p ^ q

def reachable(s, t, length):
    return ((s & t) if length % 2 else (s & ~t)).bit_count() <= length // 2

def walk(s, t, length):
    assert reachable(s, t, length)
    result = [s]
    for remaining in reversed(range(length)):
        free = ALL ^ result[-1]
        result.append(next(free ^ p for p in bits(free)
                           if reachable(free ^ p, t, remaining)))
    assert result[-1] == t
    return result

def path(g, a, b, length):
    p = [a, *range(len(g), len(g) + length - 1), b]
    nx.add_path(g, p)
    return p

def put(f, v, s):
    assert v not in f or f[v] == s
    f[v] = s

def check(g, f):
    assert set(f) == set(g)
    assert all(0 <= s <= ALL and s.bit_count() == 5 for s in f.values())
    assert all(not (f[u] & f[v]) for u, v in g.edges)

H = nx.empty_graph(16)
nx.add_cycle(H, range(4))
caps, faces = [], []
for i in range(2):
    w, x = i, i + 2
    a, b, y, c, d, z = range(4 + 6*i, 10 + 6*i)
    H.add_edges_from([(x,a),(x,b),(a,y),(b,y),(y,c),(y,d),(c,z),(d,z)])
    ab = path(H, a, b, 11)
    cd = path(H, c, d, 11)
    zw = path(H, z, w, 7)
    caps.append((w,x,a,b,y,c,d,z,ab,cd,zw))
    faces.extend([[x]+ab, [y]+ab, [y]+cd, [z]+cd,
                  [x,a,y,c]+zw+[(x-1)%4], [x,b,y,d]+zw+[(x+1)%4]])

# Certify that these are the faces of a sphere embedding, including the
# chosen seam faces, rather than relying on an arbitrary planar embedding.
assert len(H) - H.number_of_edges() + len(faces) == 2
links = {v: nx.Graph() for v in H}
inc = Counter()
for F in faces:
    assert len(set(F)) == len(F) == H.subgraph(F).number_of_edges() == 13
    for j, v in enumerate(F):
        u, t = F[j-1], F[(j+1)%13]
        inc[tuple(sorted((u,v)))] += 1
        links[v].add_edge(u,t)
assert inc == Counter({tuple(sorted(e)):2 for e in H.edges})
assert all(set(links[v]) == set(H[v]) and nx.is_connected(links[v]) for v in H)

wheel = nx.empty_graph(4)
sp = [path(wheel, 0, i+1, 4) for i in range(3)]
rim = [path(wheel, i+1, (i+1)%3+1, 5) for i in range(3)]
Wfaces = [sp[i]+rim[i][1:]+sp[(i+1)%3][-2:0:-1] for i in range(3)]
f = {0:31}
for i, (a,b) in enumerate([(0,1),(2,3),(4,0)]):
    end = 31 ^ mask([a,b,5+2*i,6+2*i])
    for v,s in zip(sp[i], walk(31,end,4)):
        put(f,v,s)
for r in rim:
    for v,s in zip(r, walk(f[r[0]],f[r[-1]],5)):
        put(f,v,s)
check(wheel,f)

def parity_dist(g):
    all_d = {}
    for u in g:
        d = {(u,0):0}
        q = deque(d)
        while q:
            v,b = q.popleft()
            for n in g[v]:
                state = (n,1-b)
                if state not in d:
                    d[state] = d[v,b]+1
                    q.append(state)
        all_d[u] = d
    return all_d

hd, wd = parity_dist(H), parity_dist(wheel)
def og(d):
    return min(d[u].get((u,1),10**6) for u in d)
assert og(hd) == og(wd) == 13
for F in faces:
    for j,u in enumerate(F):
        for h in range(1,13):
            v = F[(j+h)%13]
            assert hd[u][v,h%2] == h and hd[u][v,1-h%2] == 13-h

def extend(face_id, coloring):
    i, typ = divmod(face_id,6)
    w,x,a,b,y,c,d,z,ab,cd,zw = caps[i]
    g = dict(coloring)
    if typ < 2:
        t = g[[x,y][typ]]
        put(g,x,t); put(g,y,t)
        zm, wm, _ = moves(t)
        put(g,z,zm); put(g,w,wm)
    elif typ < 4:
        t = g[[y,z][typ-2]]
        put(g,y,t); put(g,z,t)
        xm, _, wm = moves(t)
        put(g,x,xm); put(g,w,wm)

    other = caps[1-i]
    ow,ox,oa,ob,oy,oc,od,oz,*_ = other
    q = g[ow] if ow in g else g[ox] if ox in g else common(g[x],g[w])
    put(g,ow,q); put(g,ox,q)
    ym, _, zm = moves(q)
    put(g,oy,ym); put(g,oz,zm)

    for w,x,a,b,y,c,d,z,ab,cd,zw in caps:
        for left,right,p,r in [(x,y,a,b),(y,z,c,d)]:
            if p not in g and r not in g:
                put(g,p,common(g[left],g[right]))
            if r not in g:
                put(g,r,g[p])
            if p not in g:
                put(g,p,g[r])
        for P in [ab,cd,zw]:
            if P[1] not in g:
                for v,s in zip(P,walk(g[P[0]],g[P[-1]],len(P)-1)):
                    put(g,v,s)
    check(H,g)
    return g

tested = 0
for WF in Wfaces:
    for h,F in enumerate(faces):
        for shift in range(13):
            for sign in (-1,1):
                pre = {F[(shift+sign*j)%13]:f[v] for j,v in enumerate(WF)}
                extension = extend(h,pre)
                assert all(extension[v] == s for v,s in pre.items())
                tested += 1

print("H and wheel (vertices,edges,odd girth):",
      (len(H),H.number_of_edges(),og(hd)),
      (len(wheel),wheel.number_of_edges(),og(wd)))
print("All disk boundary parity-distance matrices agree with C13.")
print("Wheel (spokes outward, rims forward), 11-bit masks in decimal:",
      [[f[v] for v in P] for P in sp+rim])
print("Checked full (11:5) disk extensions:",tested,"of",3*12*26)
n = 12*26
print("Labeled triples and orbits under wheel symmetry alone:",
      n**3,(n**3+2*n)//6)
print("Glued order and size:",len(wheel)+3*(len(H)-13),
      wheel.number_of_edges()+3*(H.number_of_edges()-13))
```
