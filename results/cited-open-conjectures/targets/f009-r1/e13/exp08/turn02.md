```python
from itertools import permutations, product
from math import gcd

def audit(kind, H, k):
    cycle = ([(1,0),(0,1),(-1,-1)] if kind == "triangle" else
             [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)])
    V = [(2*k*x,2*k*y) for x,y in cycle]
    edges = list(zip(V,V[1:]+V[:1]))
    def cross(a,b,p):
        return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
    plane = {frozenset([a]): (0,[a]) for a in V}
    for a,b in edges:
        dx,dy = b[0]-a[0], b[1]-a[1]
        l = gcd(abs(dx),abs(dy))
        plane[frozenset([a,b])] = (1,[(a[0]+j*(dx//l),a[1]+j*(dy//l))
                                         for j in range(l+1)])
    plane[frozenset(V)] = (2,[p for p in product(range(-2*k,2*k+1),repeat=2)
                               if all(cross(a,b,p)>=0 for a,b in edges)])
    cube = {f:list(product(*[(z*H,) if z else range(-H,H+1) for z in f]))
            for f in product((-1,0,1),repeat=3)}

    G = []
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        G.extend([(p,sign,1)] if kind=="triangle" else [(p,1,1),(p,-1,-1)])
    def act_y(g,y):
        p,s,_ = g
        return tuple(s*y[i] for i in p)
    def act_u(g,u):
        p,_,v = g
        w = (*u,0)
        return (v*(w[p[0]]-w[p[2]]),v*(w[p[1]]-w[p[2]]))
    def act_face(g,f,F):
        return act_y(g,f),frozenset(act_u(g,u) for u in F)
    def ry(y):
        return ((y[0]-y[2])%2,(y[1]-y[2])%2)
    def ru(u):
        return (u[0]%2,u[1]%2)

    seen,examples = set(),{}
    total,passed = [0]*6,[0]*6
    for f,F in product(cube,plane):
        if (f,F) in seen:
            continue
        images = [act_face(g,f,F) for g in G]
        stab = [g for g,image in zip(G,images) if image==(f,F)]
        orbit = set(images)
        assert not seen.intersection(orbit) and len(orbit)*len(stab)==len(G)
        seen.update(orbit)
        d = f.count(0)+plane[F][0]
        total[d] += 1
        Y = {ry(y):y for y in cube[f] if all(act_y(g,y)==y for g in stab)}
        U = {ru(u):u for u in plane[F][1] if all(act_u(g,u)==u for g in stab)}
        match = Y.keys() & U.keys()
        if match:
            passed[d] += 1
            r = min(match)
            assert all(act_y(g,Y[r])==Y[r] and act_u(g,U[r])==U[r] for g in stab)
        else:
            examples.setdefault(d,(f,sorted(F),stab,sorted(Y),sorted(U)))
    assert len(seen)==len(cube)*len(plane)
    print(kind,'H,k =',H,k,'base face orbits by dimension 0..5:',total,
          'passing:',passed)
    for d,example in sorted(examples.items()):
        print(' failed dimension',d,'(cube pattern, polygon vertices, stabilizer, '
              'fixed cube residues, fixed polygon residues):',example)
    # Endpoints form one orbit; the full interval forms another. Its independent
    # reflection fixes 0, so appending it cannot repair a base parity mismatch.
    print(' dim>1 passing/required, base:',
          (sum(passed[2:]),sum(total[2:])), 'with independent interval:',
          (sum(passed[2:])+sum(passed[1:]),sum(total[2:])+sum(total[1:])))

audit("triangle",1,1)
audit("hexagon",1,1)
audit("hexagon",1,2)
```
