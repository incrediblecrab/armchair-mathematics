```python
from collections import defaultdict
from itertools import combinations

for p in (7, 1021):
    k, s, h = 3, 2, (p - 1) // 3
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    P = [(t, pow(t, 1+h, p), pow(t, 1+2*h, p)) for t in range(p)]
    keys, exceptional = set(), set()
    eps = 0
    for r in range(p):
        if r == 1:
            continue
        a = (P[r][1]-1)*inv[(r-1) % p] % p
        b = (P[r][2]-1)*inv[(r-1) % p] % p
        if a:
            keys.add((pow(a, k, p), b*inv[a]**s % p))
        elif b:
            exceptional.add(pow(b, k, p))
        else:
            eps = 1

    U = [pow(t, h, p) for t in range(p)]
    classes = defaultdict(set)
    for (t, y, z), (v, w, q) in combinations(P, 2):
        direction = ((w-y)*inv[v-t] % p, (q-z)*inv[v-t] % p)
        if t == 0 or U[t] == U[v]:
            label = (U[v],)
        else:
            label = tuple(sorted((U[t], U[v])))
        classes[label].add(direction)
    direct = set.union(*classes.values())
    sizes = sorted(len(values) for values in classes.values())
    orbit_count = k*len(keys) + k*len(exceptional) + eps
    assert sizes == [1, 1, 1, h, h, h]
    assert len(direct) == sum(sizes) == orbit_count == p+2

    reps = [next(t for t in range(1,p) if U[t] == u) for u in sorted(set(U[1:]))]
    (a,b,c), (d,e,f), (g,i,j) = [P[t] for t in reps]
    det = (a*(e*j-f*i) - b*(d*j-f*g) + c*(d*i-e*g)) % p
    assert det
    print("p,h,N,J,eps,D:", p,h,len(keys),len(exceptional),eps,orbit_count)
    print("nonplanarity witness t:", [0]+reps, "det:", det)
    print("ray and cross-ray direction counts:", sizes)
    if p == 7:
        print("regular keys:", sorted(keys), "exceptional keys:", sorted(exceptional))
        print("all directions (1,y,z), listed as (y,z):", sorted(direct))
```
