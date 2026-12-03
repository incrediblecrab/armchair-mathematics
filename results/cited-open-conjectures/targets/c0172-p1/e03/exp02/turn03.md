```python
from itertools import combinations, product, permutations
from collections import Counter

O, L, R = (0,2,8,3), (0,1,7,3), (1,4,8,7)
faces = [(0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8)]
core = {tuple(sorted((a,b))) for q in faces+[O,L,R] for a,b in zip(q,q[1:]+q[:1])}
templates = [tuple(map(int,s)) for s in ('021310312','021311302','031310212')]
def seen(edges,c):
    nb = [set() for _ in c]
    for a,b in edges:
        assert a != b
        nb[a].add(b)
        nb[b].add(a)
    counts = tuple(len({c[b] for b in n}) for n in nb)
    assert all(k >= min(3,len(n)) for k,n in zip(counts,nb))
    return counts

def fill(edges,c,rim,m,rot,marks):
    a,x,b,y = rim[rot:]+rim[:rot]
    for inner in product(range(4),repeat=m-1):
        col = c+inner
        path = (x,)+tuple(range(len(c),len(col)))+(y,)
        triangles = [(z,u,v) for u,v in zip(path,path[1:]) for z in (a,b)]
        if any(len({col[t] for t in f}) != 3 for f in triangles):
            continue
        es = set(edges)
        for j,f in enumerate(triangles):
            es.update(tuple(sorted(e)) for e in combinations(f,2))
            if marks>>j & 1:
                g = len(col)
                col += (6-sum(col[t] for t in f),)
                es.update((t,g) for t in f)
        # New path vertices and guards must pass the open-neighborhood test.
        if all(len({col[v if u==t else u] for u,v in es if t in (u,v)}) >= 3
               for t in range(len(c),len(col))):
            seen(es,col)
            return es,col
    raise AssertionError((rim,m,rot,marks,c))

for c in templates:
    print('Template', ''.join(map(str,c)), 'O,L,R',
          [''.join(str(c[i]) for i in q) for q in (O,L,R)],
          'colors seen on bare frame', seen(core,c))

regular = templates[0]
seams = 0
for offset,sign,child in product(range(4),(1,-1),templates):
    target = tuple(regular[L[(offset+sign*j)%4]] for j in range(4))
    p, = [p for p in permutations(range(4)) if tuple(p[child[i]] for i in O)==target]
    seen(core,tuple(p[x] for x in child))
    seams += 1
print('Rainbow-seam gluings verified (8 identifications times 3 child templates):',seams)

checked = Counter()
for rm,rr in product((2,3),(0,1)):
    right = (R,rm,rr,(1<<(2*rm))-1)
    fill(core,regular,*right)
    for lm,lr in product((1,2,3),(0,1)):
        # For a length-two terminal, use BB or CC so that R has equal poles.
        c = templates[1+rr] if lm==2 else regular
        er,cr = fill(core,c,*right)
        for marks in range(1<<(2*lm)):
            e,z = fill(er,cr,L,lm,lr,marks)
            seen(e,z)
            assert tuple(z[i] for i in O)==(0,1,2,3)
            checked[lm] += 1
print('Fully checked single-frame bases by terminal length:',dict(checked),
      'total',sum(checked.values()))
```
