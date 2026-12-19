```python
from itertools import product, combinations

Z = (0,0,0,0)
T = (0,1,0,0)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(n,a): return tuple(n*x for x in a)
def mul(a,b):
    v = [0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    for k in (6,5,4):
        for j,c in enumerate((-1,-4,4,1)):
            v[k-4+j] += c*v[k]
    return tuple(v[:4])
def res(v):
    a,b,c,d = v
    return ((a+c-d)%3,(b-c+2*d)%3)
def box(n,o):
    return {add(o,v) for v in product(*(range(k) for k in n))}
def odd_diffs(A,B):
    out = set()
    for a,b in product(A,B):
        h = sub(b,a)
        if h in out: out.remove(h)
        else: out.add(h)
    return out

I = [i for i in range(15) if i%5]
P = [((2,0,0,0),Z),(T,(1,0,0,0))]
for i in range(1,15):
    P.append(tuple(sub(mul(T,a),b) for a,b in zip(P[i],P[i-1])))
edges = [(i,j) for i,j in combinations(I,2) if (j-i)%5==0]
for small,big in [((2,2,2,1),(3,3,6,1)), ((2,2,2,2),(3,3,3,6))]:
    top = tuple(n-1 for n in small)
    # Require containment of the common small box and exact prime-ideal
    # compatibility on both small--big edges of each triangle.
    offsets = product(*(range(a-b,1) for a,b in zip(small,big)))
    off = min((o for o in offsets if res(o)==res(top)),
              key=lambda v:(sum(map(abs,v)),v))
    A,B = box(small,Z),box(big,off)
    H = {i:B if 5<i<10 else A for i in I}
    assert A <= B
    failed = []
    for i,j in edges:
        D = odd_diffs(H[i],H[j])
        assert D
        if any(res(v)!=(0,0) for v in D): failed.append((i,j))
    assert failed==[(1,11),(2,12),(3,13),(4,14)]
    dx,dy = (sub(b,a) for a,b in zip(P[1],P[11]))
    assert res(top)!=(0,0)
    N = sum(map(len,H.values()))
    for M in range(1000):
        u = sub(top,scale(M,dy)),scale(M,dx),dx
        fibers = {}
        for i in I:
            v = add(mul(u[0],P[i][0]),mul(u[1],P[i][1]))
            for h in H[i]:
                fibers.setdefault(add(v,mul(dx,h)),[]).append((i,h))
        if len(fibers)==N-1: break
    else: raise AssertionError("no one-tie normal found")
    print("small, big, big offset:",small,big,off)
    print("point count, common heights, vertical levels:",
          N,len(set.intersection(*H.values())),len(set.union(*H.values())))
    print("failed step-5 edges:",failed)
    print("M, normal, m_S, nonsingleton fibers:",M,u,len(fibers),
          [v for v in fibers.values() if len(v)>1])
```
