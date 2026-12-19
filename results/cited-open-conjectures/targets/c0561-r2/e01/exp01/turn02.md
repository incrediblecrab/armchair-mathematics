```python
from math import comb

def weight(m,p,e):
    return comb(m,e)*comb(m-e,p)*2**(m-p-e)

def orbitdim(m,p,e):
    return m-max(p,e)+min(p,e,m-p-e)

def snap(m,d,p,e):
    u,v = sorted((p,e))
    return min(u,v-(m-d)),v

# Check the single-orbit VC formula against literal traces, not a DP.
literal = 0
for m in range(1,7):
    pairs = [3 << (2*h) for h in range(m)]
    orbits = {}
    for A in range(1 << (2*m)):
        p = sum((A&q)==q for q in pairs)
        e = sum((A&q)==0 for q in pairs)
        orbits.setdefault((p,e),[]).append(A)
    probes = [sum(pairs[:a]) + sum(1 << (2*h) for h in range(a,a+b))
              for a in range(m+1) for b in range(m-a+1)]
    for (p,e), members in orbits.items():
        dim = max(S.bit_count() for S in probes
                  if len({A&S for A in members}) == 1 << S.bit_count())
        assert dim == orbitdim(m,p,e)
        literal += 1
print("literal orbit dimensions checked:",literal,flush=True)

# Test a uniform certificate: sort each profile by complementation, then
# snap only those of rank > d onto rank d, holding the empty count fixed.
eligible = changed = 0
for m in range(1,65):
    W = {(p,e):weight(m,p,e) for p in range(m+1) for e in range(m-p+1)}
    for (p,e),w in W.items():
        for d in range(max(1,orbitdim(m,p,e)),m+1):
            P,E = snap(m,d,p,e)
            assert (P,E) in W and m+P-E <= d and W[P,E] >= w
            if min(p,e) != P:
                assert W[P,E] > w
                changed += 1
            eligible += 1
print("profile/parameter triples certified:",eligible,"strict snaps:",changed,flush=True)

# Independent enumeration at the matching-star parameters: enumerate every
# increasing staircase, without orienting it or pruning by the size bound.
def census(m,d):
    cells = [(p,e) for p in range(m+1) for e in range(m-p+1)]
    W = [weight(m,*z) for z in cells]
    D = [orbitdim(m,*z) for z in cells]
    H,full = [],[]
    for a in range((d+1)//2+1):
        b = d+1-2*a
        c = m-a-b
        traces = [(i,j,l) for i in range(a+1) for j in range(a-i+1)
                  for l in range(b+1)]
        H.append([sum(1<<k for k,(i,j,l) in enumerate(traces)
                      if p>=i and e>=j and
                      max(0,p-i-l)+max(0,e-j-b+l)<=c) for p,e in cells])
        full.append((1<<len(traces))-1)
    nxt = [[h for h,(q,f) in enumerate(cells) if p<q and e<f] for p,e in cells]
    counts = [0,0,0]
    best = [-1,-1]
    attaining = []
    best_middle = -1
    def visit(path,options,size,indim,covered):
        nonlocal best_middle
        counts[0] += 1
        if indim <= d:
            counts[1] += 1
            best[0] = max(best[0],size)
            snapped = [snap(m,d,*cells[h]) for h in path]
            assert all(p<q and e<f for (p,e),(q,f) in zip(snapped,snapped[1:]))
            assert sum(weight(m,*z) for z in snapped) >= size
        if all(v!=f for v,f in zip(covered,full)):
            assert indim <= d
            counts[2] += 1
            if size > best[1]:
                best[1] = size
                attaining.clear()
            if size == best[1]:
                attaining.append([cells[h] for h in path])
            if any(d < m+cells[h][0]-cells[h][1] < 2*m-d for h in path):
                best_middle = max(best_middle,size)
        for h in options:
            visit(path+(h,),nxt[h],size+W[h],max(indim,D[h]),
                  tuple(v|row[h] for v,row in zip(covered,H)))
    visit((),range(len(cells)),0,0,(0,)*len(H))
    print("m,d:",m,d,"all / orbit-eligible / VC-eligible (incl empty):",counts)
    print("orbit-relaxed / exact maxima:",best,"binomial:",comb(2*m,d))
    print("exact maximizers:",attaining)
    print("best VC-eligible size using a strictly middle rank:",best_middle)
census(15,7)
```
